//! 第 2 段 IR 部分グラフ DAG キャッシュ向けアリアドネ要約の無損失直列化・部分グラフ digest・キャッシュ統計。
//!
//! 注意: `SubgraphCacheStats` は内部計測・単体/統合テスト検証専用であり、
//! `ResponseEnvelope` / `EvidenceDoc` へ出力してはならない（`--no-cache` バイト完全一致不変条件）。

use crate::shigure_bridge::{COMPILER_BACKEND_VERSION, CompileCtx};
use archsig_common::canonical::sha256_digest;
use archsig_ir::{
    IrError, SubgraphCacheKey, WireJson, WireJsonExt, load_subgraph_cache, save_subgraph_cache,
};
use archsig_shigure::algebra::ariadne::{
    AriadneLocalSummary, AriadneMergeNode, AriadnePatchInput, build_ariadne_merge_tree,
    eliminate_local_patch, synthesize_merge_children,
};
use archsig_shigure::algebra::poly::{AlgebraError, ExprBindings, Poly};
use archsig_shigure::algebra::scalar::{FpElem, Rat};
use archsig_shigure::algebra::syzygy::FieldCoeff;
use archsig_shigure::ir::term::{PolyExpr, ScalarLit};
use archsig_shigure::limits::ShigureLimits;
use num_bigint::BigInt;
use std::collections::{BTreeMap, BTreeSet};
use std::str::FromStr;

/// 内部検証用の第 2 段部分グラフ DAG キャッシュ命中統計（出力封筒へは非露出）。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SubgraphCacheStats {
    pub leaf_hits: usize,
    pub leaf_misses: usize,
    pub merge_hits: usize,
    pub merge_misses: usize,
    pub tree_hits: usize,
    pub tree_misses: usize,
}

/// 第 2 段 DAG キャッシュ用係数シリアライズ補助トレイト（`Rat` / `FpElem` 共用）。
pub(crate) trait AriadneCoeff: FieldCoeff {
    fn domain_tag(&self) -> String;
    fn encode_scalar(&self) -> String;
    fn decode_scalar(&self, raw: &str) -> Option<Self>;
    fn lit_to_coeff(&self, lit: &ScalarLit) -> Option<Self>;
    fn poly_from_expr(
        &self,
        pe: &PolyExpr,
        bind: &ExprBindings,
    ) -> Result<Poly<Self>, AlgebraError>;
}

impl AriadneCoeff for Rat {
    fn domain_tag(&self) -> String {
        "Q".to_owned()
    }

    fn encode_scalar(&self) -> String {
        format!("{}/{}", self.num(), self.den())
    }

    fn decode_scalar(&self, raw: &str) -> Option<Self> {
        let (ns, ds) = raw.split_once('/')?;
        let n = BigInt::from_str(ns).ok()?;
        let d = BigInt::from_str(ds).ok()?;
        Rat::new(n, d)
    }

    fn lit_to_coeff(&self, lit: &ScalarLit) -> Option<Self> {
        match lit {
            ScalarLit::Z(n) => Some(Rat::from_int(n.clone())),
            ScalarLit::Q { num, den } => Rat::new(num.clone(), den.clone()),
            ScalarLit::Fp { .. } => None,
        }
    }

    fn poly_from_expr(
        &self,
        pe: &PolyExpr,
        bind: &ExprBindings,
    ) -> Result<Poly<Self>, AlgebraError> {
        Poly::from_expr_q(pe, bind)
    }
}

impl AriadneCoeff for FpElem {
    fn domain_tag(&self) -> String {
        format!("Fp:{}", self.modulus())
    }

    fn encode_scalar(&self) -> String {
        self.value().to_string()
    }

    fn decode_scalar(&self, raw: &str) -> Option<Self> {
        let v = BigInt::from_str(raw).ok()?;
        Some(self.with_same_modulus(v))
    }

    fn lit_to_coeff(&self, lit: &ScalarLit) -> Option<Self> {
        match lit {
            ScalarLit::Z(n) => Some(self.with_same_modulus(n.clone())),
            ScalarLit::Fp { value, modulus } if modulus == self.modulus() => {
                Some(self.with_same_modulus(BigInt::from(value.clone())))
            }
            _ => None,
        }
    }

    fn poly_from_expr(
        &self,
        pe: &PolyExpr,
        bind: &ExprBindings,
    ) -> Result<Poly<Self>, AlgebraError> {
        Poly::from_expr_fp(pe, bind, self.modulus())
    }
}

fn limits_digest(limits: &ShigureLimits) -> String {
    sha256_digest(limits.to_json().canonical().as_bytes())
}

/// 葉パッチ `patch` と `(internal_vars, public_vars)` の正規部分グラフ SHA-256 ダイジェストを算出する。
pub(crate) fn compute_leaf_subgraph_digest<C: AriadneCoeff>(
    patch: &AriadnePatchInput<C>,
    internal_vars: &[usize],
    public_vars: &[usize],
    var_names: &[String],
    zero: &C,
) -> String {
    let mut x_names: Vec<&str> = internal_vars
        .iter()
        .map(|&i| var_names[i].as_str())
        .collect();
    x_names.sort_unstable();
    let mut z_names: Vec<&str> = public_vars.iter().map(|&i| var_names[i].as_str()).collect();
    z_names.sort_unstable();

    let mut eq_tags: Vec<String> = patch
        .equations
        .iter()
        .map(|(row, rhs)| {
            let mut terms: Vec<(&str, String)> = patch
                .var_indices
                .iter()
                .zip(row)
                .filter(|(_, c)| !c.coeff_is_zero())
                .map(|(&gv, c)| (var_names[gv].as_str(), c.encode_scalar()))
                .collect();
            terms.sort_by(|a, b| a.0.cmp(b.0));
            let term_str: Vec<String> =
                terms.into_iter().map(|(v, c)| format!("{v}:{c}")).collect();
            format!("[{}]={}", term_str.join(","), rhs.encode_scalar())
        })
        .collect();
    eq_tags.sort();

    let wire = WireJson::obj([
        ("domain", WireJson::Str(zero.domain_tag())),
        ("patch_id", WireJson::Str(patch.patch_id.clone())),
        (
            "internal",
            WireJson::Arr(
                x_names
                    .into_iter()
                    .map(|s| WireJson::Str(s.to_owned()))
                    .collect(),
            ),
        ),
        (
            "public",
            WireJson::Arr(
                z_names
                    .into_iter()
                    .map(|s| WireJson::Str(s.to_owned()))
                    .collect(),
            ),
        ),
        (
            "equations",
            WireJson::Arr(eq_tags.into_iter().map(WireJson::Str).collect()),
        ),
    ]);
    sha256_digest(wire.to_canonical_json_line().as_bytes())
}

/// 部分木要約の正規ダイジェスト（合併ノードのキャッシュキー入力および同型比較用）。
pub(crate) fn summary_public_digest<C: AriadneCoeff>(
    summary: &AriadneLocalSummary<C>,
    var_names: &[String],
    zero: &C,
) -> String {
    let z_names: Vec<WireJson> = summary
        .public_vars
        .iter()
        .map(|&v| WireJson::Str(var_names[v].clone()))
        .collect();
    let eq_wire: Vec<WireJson> = summary
        .public_equations
        .iter()
        .map(|(row, rhs)| {
            let mut items: Vec<WireJson> = row
                .iter()
                .map(|c| WireJson::Str(c.encode_scalar()))
                .collect();
            items.push(WireJson::Str(rhs.encode_scalar()));
            WireJson::Arr(items)
        })
        .collect();
    let wire = WireJson::obj([
        ("domain", WireJson::Str(zero.domain_tag())),
        ("public_vars", WireJson::Arr(z_names)),
        ("inconsistent", WireJson::Bool(summary.public_inconsistent)),
        ("public_equations", WireJson::Arr(eq_wire)),
    ]);
    sha256_digest(wire.to_canonical_json_line().as_bytes())
}

fn encode_summary<C: AriadneCoeff>(
    summary: &AriadneLocalSummary<C>,
    var_names: &[String],
) -> WireJson {
    let str_vec = |xs: &[usize]| -> WireJson {
        WireJson::Arr(
            xs.iter()
                .map(|&v| WireJson::Str(var_names[v].clone()))
                .collect(),
        )
    };
    let coeff_vec = |cs: &[C]| -> WireJson {
        WireJson::Arr(
            cs.iter()
                .map(|c| WireJson::Str(c.encode_scalar()))
                .collect(),
        )
    };
    let coeff_mat =
        |m: &[Vec<C>]| -> WireJson { WireJson::Arr(m.iter().map(|r| coeff_vec(r)).collect()) };
    let pub_eqs = WireJson::Arr(
        summary
            .public_equations
            .iter()
            .map(|(r, rhs)| {
                WireJson::obj([
                    ("row", coeff_vec(r)),
                    ("rhs", WireJson::Str(rhs.encode_scalar())),
                ])
            })
            .collect(),
    );
    WireJson::obj([
        ("patch_id", WireJson::Str(summary.patch_id.clone())),
        ("internal_names", str_vec(&summary.internal_vars)),
        ("public_names", str_vec(&summary.public_vars)),
        ("public_equations", pub_eqs),
        (
            "public_inconsistent",
            WireJson::Bool(summary.public_inconsistent),
        ),
        (
            "inconsistency_cert",
            summary
                .inconsistency_cert
                .as_ref()
                .map_or(WireJson::Null, |c| coeff_vec(c)),
        ),
        ("rec_const", coeff_vec(&summary.rec_const)),
        ("rec_from_z", coeff_mat(&summary.rec_from_z)),
        (
            "internal_kernel_basis",
            coeff_mat(&summary.internal_kernel_basis),
        ),
        ("section_verified", WireJson::Bool(summary.section_verified)),
    ])
}

fn decode_summary<C: AriadneCoeff>(
    wire: &WireJson,
    expected_internal: &[usize],
    expected_public: &[usize],
    var_names: &[String],
    zero: &C,
) -> Option<AriadneLocalSummary<C>> {
    let obj = wire.as_obj("AriadneSummary").ok()?;
    let patch_id = obj.get("patch_id")?.as_str("patch_id").ok()?.to_owned();

    let mut x_sorted = expected_internal.to_vec();
    x_sorted.sort_unstable();
    x_sorted.dedup();
    let mut z_sorted = expected_public.to_vec();
    z_sorted.sort_unstable();
    z_sorted.dedup();

    let dec_names = |key: &str, expected: &[usize]| -> Option<()> {
        let arr = obj.get(key)?.as_arr(key).ok()?;
        if arr.len() != expected.len() {
            return None;
        }
        for (item, &gv) in arr.iter().zip(expected) {
            if item.as_str(key).ok()? != var_names[gv] {
                return None;
            }
        }
        Some(())
    };
    dec_names("internal_names", &x_sorted)?;
    dec_names("public_names", &z_sorted)?;

    let dec_vec = |w: &WireJson| -> Option<Vec<C>> {
        let arr = w.as_arr("vec").ok()?;
        arr.iter()
            .map(|el| el.as_str("scalar").ok().and_then(|s| zero.decode_scalar(s)))
            .collect()
    };
    let dec_mat = |w: &WireJson| -> Option<Vec<Vec<C>>> {
        let arr = w.as_arr("mat").ok()?;
        arr.iter().map(dec_vec).collect()
    };

    let eq_arr = obj
        .get("public_equations")?
        .as_arr("public_equations")
        .ok()?;
    let mut public_equations = Vec::with_capacity(eq_arr.len());
    for eq_w in eq_arr {
        let eo = eq_w.as_obj("pub_eq").ok()?;
        let row = dec_vec(eo.get("row")?)?;
        if row.len() != z_sorted.len() {
            return None;
        }
        let rhs = zero.decode_scalar(eo.get("rhs")?.as_str("rhs").ok()?)?;
        public_equations.push((row, rhs));
    }
    let public_inconsistent = obj
        .get("public_inconsistent")?
        .as_bool("public_inconsistent")
        .ok()?;
    let inconsistency_cert = match obj.get("inconsistency_cert")? {
        WireJson::Null => None,
        other => Some(dec_vec(other)?),
    };
    let rec_const = dec_vec(obj.get("rec_const")?)?;
    let rec_from_z = dec_mat(obj.get("rec_from_z")?)?;
    let internal_kernel_basis = dec_mat(obj.get("internal_kernel_basis")?)?;
    let section_verified = obj
        .get("section_verified")?
        .as_bool("section_verified")
        .ok()?;
    if rec_const.len() != x_sorted.len()
        || rec_from_z.len() != x_sorted.len()
        || rec_from_z.iter().any(|r| r.len() != z_sorted.len())
        || internal_kernel_basis
            .iter()
            .any(|v| v.len() != x_sorted.len())
    {
        return None;
    }
    Some(AriadneLocalSummary {
        patch_id,
        internal_vars: x_sorted,
        public_vars: z_sorted,
        public_equations,
        public_inconsistent,
        inconsistency_cert,
        rec_const,
        rec_from_z,
        internal_kernel_basis,
        section_verified,
    })
}

pub(crate) enum AriadneCacheError {
    Alg(AlgebraError),
    Ir(IrError),
}

impl From<AlgebraError> for AriadneCacheError {
    fn from(err: AlgebraError) -> Self {
        Self::Alg(err)
    }
}

pub(crate) struct AriadneCacheCtx<'a, C> {
    pub(crate) ctx: &'a CompileCtx<'a>,
    pub(crate) var_names: &'a [String],
    pub(crate) zero: &'a C,
    pub(crate) limits: &'a ShigureLimits,
}

/// 第 2 段キャッシュ付き葉パッチ局所消去（`no_cache` 時は一切 I/O せず計算結果と同一）。
pub(crate) fn eliminate_leaf_cached<C: AriadneCoeff>(
    ac: &AriadneCacheCtx<'_, C>,
    patch: &AriadnePatchInput<C>,
    internal_vars: &[usize],
    public_vars: &[usize],
    stats: &mut SubgraphCacheStats,
) -> Result<AriadneLocalSummary<C>, AriadneCacheError> {
    let &AriadneCacheCtx {
        ctx,
        var_names,
        zero,
        limits,
    } = ac;
    let (false, Some(state_dir)) = (ctx.no_cache, ctx.state_dir) else {
        stats.leaf_misses += 1;
        return eliminate_local_patch(patch, internal_vars, public_vars, zero, limits)
            .map_err(AriadneCacheError::Alg);
    };
    let sub_digest =
        compute_leaf_subgraph_digest(patch, internal_vars, public_vars, var_names, zero);
    let key = SubgraphCacheKey {
        kind: "ariadne_leaf".to_owned(),
        subgraph_digest: sub_digest,
        limits_digest: limits_digest(limits),
        solver_version: COMPILER_BACKEND_VERSION.to_owned(),
    };
    match load_subgraph_cache(state_dir, &key) {
        Ok(Some(payload)) => {
            if let Some(decoded) =
                decode_summary(&payload, internal_vars, public_vars, var_names, zero)
                && decoded.patch_id == patch.patch_id
            {
                stats.leaf_hits += 1;
                return Ok(decoded);
            }
        }
        Ok(None) => {}
        Err(e) if e.code == "symlink_rejected" => return Err(AriadneCacheError::Ir(e)),
        Err(_) => {}
    }
    stats.leaf_misses += 1;
    let computed = eliminate_local_patch(patch, internal_vars, public_vars, zero, limits)
        .map_err(AriadneCacheError::Alg)?;
    if let Err(e) = save_subgraph_cache(state_dir, &key, &encode_summary(&computed, var_names))
        && e.code == "symlink_rejected"
    {
        return Err(AriadneCacheError::Ir(e));
    }
    Ok(computed)
}

/// 第 2 段キャッシュ付き合併ノード消去。
pub(crate) fn synthesize_merge_cached<C: AriadneCoeff>(
    ac: &AriadneCacheCtx<'_, C>,
    merge_id: &str,
    children: &[AriadneLocalSummary<C>],
    eliminated_vars: &[usize],
    public_vars: &[usize],
    stats: &mut SubgraphCacheStats,
) -> Result<AriadneLocalSummary<C>, AriadneCacheError> {
    let &AriadneCacheCtx {
        ctx,
        var_names,
        zero,
        limits,
    } = ac;
    let (false, Some(state_dir)) = (ctx.no_cache, ctx.state_dir) else {
        stats.merge_misses += 1;
        return synthesize_merge_children(
            merge_id,
            children,
            eliminated_vars,
            public_vars,
            zero,
            limits,
        )
        .map_err(AriadneCacheError::Alg);
    };
    let child_digests: Vec<WireJson> = children
        .iter()
        .map(|cs| WireJson::Str(summary_public_digest(cs, var_names, zero)))
        .collect();
    let mut elim_names: Vec<String> = eliminated_vars
        .iter()
        .map(|&v| var_names[v].clone())
        .collect();
    elim_names.sort();
    let mut pub_names: Vec<String> = public_vars.iter().map(|&v| var_names[v].clone()).collect();
    pub_names.sort();
    let merge_wire = WireJson::obj([
        ("domain", WireJson::Str(zero.domain_tag())),
        ("children", WireJson::Arr(child_digests)),
        (
            "eliminated",
            WireJson::Arr(elim_names.into_iter().map(WireJson::Str).collect()),
        ),
        (
            "public",
            WireJson::Arr(pub_names.into_iter().map(WireJson::Str).collect()),
        ),
    ]);
    let key = SubgraphCacheKey {
        kind: "ariadne_merge".to_owned(),
        subgraph_digest: sha256_digest(merge_wire.to_canonical_json_line().as_bytes()),
        limits_digest: limits_digest(limits),
        solver_version: COMPILER_BACKEND_VERSION.to_owned(),
    };
    match load_subgraph_cache(state_dir, &key) {
        Ok(Some(payload)) => {
            if let Some(mut decoded) =
                decode_summary(&payload, eliminated_vars, public_vars, var_names, zero)
            {
                decoded.patch_id = merge_id.to_owned();
                stats.merge_hits += 1;
                return Ok(decoded);
            }
        }
        Ok(None) => {}
        Err(e) if e.code == "symlink_rejected" => return Err(AriadneCacheError::Ir(e)),
        Err(_) => {}
    }
    stats.merge_misses += 1;
    let computed = synthesize_merge_children(
        merge_id,
        children,
        eliminated_vars,
        public_vars,
        zero,
        limits,
    )
    .map_err(AriadneCacheError::Alg)?;
    if let Err(e) = save_subgraph_cache(state_dir, &key, &encode_summary(&computed, var_names))
        && e.code == "symlink_rejected"
    {
        return Err(AriadneCacheError::Ir(e));
    }
    Ok(computed)
}

fn encode_merge_node(node: &AriadneMergeNode, var_names: &[String]) -> WireJson {
    match node {
        AriadneMergeNode::Leaf(idx) => WireJson::obj([
            ("kind", WireJson::Str("leaf".to_owned())),
            ("leaf", WireJson::Nat(*idx as u64)),
        ]),
        AriadneMergeNode::Merge {
            id,
            children,
            eliminated_vars,
            public_vars,
        } => WireJson::obj([
            ("kind", WireJson::Str("merge".to_owned())),
            ("id", WireJson::Str(id.clone())),
            (
                "children",
                WireJson::Arr(
                    children
                        .iter()
                        .map(|c| encode_merge_node(c, var_names))
                        .collect(),
                ),
            ),
            (
                "eliminated",
                WireJson::Arr(
                    eliminated_vars
                        .iter()
                        .map(|&v| WireJson::Str(var_names[v].clone()))
                        .collect(),
                ),
            ),
            (
                "public",
                WireJson::Arr(
                    public_vars
                        .iter()
                        .map(|&v| WireJson::Str(var_names[v].clone()))
                        .collect(),
                ),
            ),
        ]),
    }
}

struct MergeTreeDecodeCtx<'a> {
    leaf_count: usize,
    name_to_idx: &'a BTreeMap<&'a str, usize>,
    leaf_vars: &'a [BTreeSet<usize>],
    total_var_leaf_count: &'a BTreeMap<usize, usize>,
    candidate_set: &'a BTreeSet<usize>,
    max_depth: usize,
}

type DecodedMergeSubtree = (AriadneMergeNode, BTreeSet<usize>, BTreeMap<usize, usize>);

fn decode_merge_node_checked(
    wire: &WireJson,
    dctx: &MergeTreeDecodeCtx<'_>,
    seen_leaves: &mut BTreeSet<usize>,
    seen_eliminated: &mut BTreeSet<usize>,
    depth: usize,
) -> Option<DecodedMergeSubtree> {
    if depth > dctx.max_depth {
        return None;
    }
    let obj = wire.as_obj("AriadneMergeNode").ok()?;
    match obj.get("kind")?.as_str("kind").ok()? {
        "leaf" => {
            let WireJson::Nat(idx_u64) = obj.get("leaf")? else {
                return None;
            };
            let idx = *idx_u64 as usize;
            if idx >= dctx.leaf_count || !seen_leaves.insert(idx) {
                return None;
            }
            let counts: BTreeMap<usize, usize> =
                dctx.leaf_vars[idx].iter().map(|&v| (v, 1usize)).collect();
            Some((
                AriadneMergeNode::Leaf(idx),
                dctx.leaf_vars[idx].clone(),
                counts,
            ))
        }
        "merge" => {
            let id = obj.get("id")?.as_str("id").ok()?.to_owned();
            let ch_arr = obj.get("children")?.as_arr("children").ok()?;
            if ch_arr.is_empty() {
                return None;
            }
            let mut children = Vec::with_capacity(ch_arr.len());
            let mut child_union = BTreeSet::new();
            let mut subtree_counts: BTreeMap<usize, usize> = BTreeMap::new();
            for cw in ch_arr {
                let (cnode, cvars, ccounts) =
                    decode_merge_node_checked(cw, dctx, seen_leaves, seen_eliminated, depth + 1)?;
                children.push(cnode);
                child_union.extend(cvars);
                for (v, cnt) in ccounts {
                    *subtree_counts.entry(v).or_insert(0) += cnt;
                }
            }
            let dec_vars = |key: &str| -> Option<Vec<usize>> {
                let arr = obj.get(key)?.as_arr(key).ok()?;
                let mut out = Vec::with_capacity(arr.len());
                let mut dedup = BTreeSet::new();
                for item in arr {
                    let s = item.as_str(key).ok()?;
                    let vi = *dctx.name_to_idx.get(s)?;
                    if !dedup.insert(vi) {
                        return None;
                    }
                    out.push(vi);
                }
                Some(out)
            };
            let eliminated_vars = dec_vars("eliminated")?;
            let public_vars = dec_vars("public")?;
            let elim_set: BTreeSet<usize> = eliminated_vars.iter().copied().collect();
            let pub_set: BTreeSet<usize> = public_vars.iter().copied().collect();
            if elim_set.iter().any(|v| dctx.candidate_set.contains(v)) {
                return None;
            }
            if !elim_set.is_disjoint(&pub_set) {
                return None;
            }
            // 各消去変数は全葉の出現がこの部分木内に閉じ切っており、かつ木全体で 1 回のみ消去されること
            for &v in &elim_set {
                let sub_cnt = subtree_counts.get(&v).copied().unwrap_or(0);
                let tot_cnt = dctx.total_var_leaf_count.get(&v).copied().unwrap_or(0);
                if sub_cnt == 0 || sub_cnt != tot_cnt {
                    return None;
                }
                if !seen_eliminated.insert(v) {
                    return None;
                }
            }
            let mut combined = elim_set;
            combined.extend(pub_set.iter().copied());
            if combined != child_union {
                return None;
            }
            Some((
                AriadneMergeNode::Merge {
                    id,
                    children,
                    eliminated_vars,
                    public_vars,
                },
                pub_set,
                subtree_counts,
            ))
        }
        _ => None,
    }
}

fn decode_merge_tree_checked(
    wire: &WireJson,
    leaf_public_vars: &[Vec<usize>],
    name_to_idx: &BTreeMap<&str, usize>,
    candidate_set: &BTreeSet<usize>,
) -> Option<AriadneMergeNode> {
    let leaf_count = leaf_public_vars.len();
    if leaf_count == 0 {
        return None;
    }
    let leaf_vars: Vec<BTreeSet<usize>> = leaf_public_vars
        .iter()
        .map(|vs| vs.iter().copied().collect())
        .collect();
    let mut total_var_leaf_count: BTreeMap<usize, usize> = BTreeMap::new();
    for lv in &leaf_vars {
        for &v in lv {
            *total_var_leaf_count.entry(v).or_insert(0) += 1;
        }
    }
    let dctx = MergeTreeDecodeCtx {
        leaf_count,
        name_to_idx,
        leaf_vars: &leaf_vars,
        total_var_leaf_count: &total_var_leaf_count,
        candidate_set,
        max_depth: (leaf_count.saturating_add(16)).min(4096),
    };
    let mut seen_leaves = BTreeSet::new();
    let mut seen_eliminated = BTreeSet::new();
    let (node, root_pub, _) =
        decode_merge_node_checked(wire, &dctx, &mut seen_leaves, &mut seen_eliminated, 0)?;
    if seen_leaves.len() != leaf_count {
        return None;
    }
    if root_pub.iter().any(|v| !candidate_set.contains(v)) {
        return None;
    }
    Some(node)
}

/// 第 2 段キャッシュ付きアリアドネ合併木構築（`no_cache` 時は一切 I/O せず完全に同一木を返す）。
pub(crate) fn build_merge_tree_cached<C: AriadneCoeff>(
    ac: &AriadneCacheCtx<'_, C>,
    leaf_public_vars: &[Vec<usize>],
    candidate_set: &BTreeSet<usize>,
    stats: &mut SubgraphCacheStats,
) -> Result<AriadneMergeNode, AriadneCacheError> {
    let &AriadneCacheCtx {
        ctx,
        var_names,
        limits,
        ..
    } = ac;
    let (false, Some(state_dir)) = (ctx.no_cache, ctx.state_dir) else {
        stats.tree_misses += 1;
        return Ok(build_ariadne_merge_tree(leaf_public_vars, candidate_set));
    };

    let leaves_wire: Vec<WireJson> = leaf_public_vars
        .iter()
        .map(|vs| {
            let mut names: Vec<&str> = vs.iter().map(|&v| var_names[v].as_str()).collect();
            names.sort_unstable();
            names.dedup();
            WireJson::Arr(
                names
                    .into_iter()
                    .map(|s| WireJson::Str(s.to_owned()))
                    .collect(),
            )
        })
        .collect();
    let mut cand_names: Vec<&str> = candidate_set
        .iter()
        .map(|&v| var_names[v].as_str())
        .collect();
    cand_names.sort_unstable();
    let tree_wire = WireJson::obj([
        ("leaves", WireJson::Arr(leaves_wire)),
        (
            "candidates",
            WireJson::Arr(
                cand_names
                    .into_iter()
                    .map(|s| WireJson::Str(s.to_owned()))
                    .collect(),
            ),
        ),
    ]);
    let key = SubgraphCacheKey {
        kind: "ariadne_tree".to_owned(),
        subgraph_digest: sha256_digest(tree_wire.to_canonical_json_line().as_bytes()),
        limits_digest: limits_digest(limits),
        solver_version: COMPILER_BACKEND_VERSION.to_owned(),
    };
    let name_to_idx: BTreeMap<&str, usize> = var_names
        .iter()
        .enumerate()
        .map(|(i, s)| (s.as_str(), i))
        .collect();
    match load_subgraph_cache(state_dir, &key) {
        Ok(Some(payload)) => {
            if let Some(decoded) =
                decode_merge_tree_checked(&payload, leaf_public_vars, &name_to_idx, candidate_set)
            {
                stats.tree_hits += 1;
                return Ok(decoded);
            }
        }
        Ok(None) => {}
        Err(e) if e.code == "symlink_rejected" => return Err(AriadneCacheError::Ir(e)),
        Err(_) => {}
    }
    stats.tree_misses += 1;
    let tree = build_ariadne_merge_tree(leaf_public_vars, candidate_set);
    if let Err(e) = save_subgraph_cache(state_dir, &key, &encode_merge_node(&tree, var_names))
        && e.code == "symlink_rejected"
    {
        return Err(AriadneCacheError::Ir(e));
    }
    Ok(tree)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shigure_bridge::CompileCtx;
    use archsig_common::control::Control;
    use archsig_common::test_support::TempDir;
    use archsig_ir::{SourceFreshness, lower_bundle};
    use archsig_lang::check::check_bundle;
    use archsig_lang::parser::{
        archmap::parse_archmap_file, law::parse_law_file, schema::parse_schema_file,
        workspace::parse_workspace_file,
    };
    use archsig_lang::span::SourceFile;

    #[test]
    fn synthesize_merge_cached_updates_patch_id_to_current_merge_id() {
        let tmp = TempDir::new("ariadne_merge_id");
        let ws = SourceFile::new(
            0,
            "archsig.workspace",
            "workspace T {\n  root \".\";\n  schemas [\"a.atoms\"];\n  laws [\"a.law\"];\n  maps [\"a.archmap\"];\n}\n".to_owned(),
        );
        let sc = SourceFile::new(
            1,
            "a.atoms",
            "schema S version 1 { entity E \"e\" { x: Q \"x\"; } }".to_owned(),
        );
        let lw = SourceFile::new(2, "a.law", "law L using S {}".to_owned());
        let mp = SourceFile::new(3, "a.archmap", "archmap M using S { origin o specification via human_adopted note \"s\"; snapshot s by o { subject e: E { x = 0; } } }".to_owned());
        let bundle = check_bundle(
            vec![ws.clone(), sc.clone(), lw.clone(), mp.clone()],
            &parse_workspace_file(&ws).unwrap(),
            &[parse_schema_file(&sc).unwrap()],
            &[parse_law_file(&lw).unwrap()],
            &[parse_archmap_file(&mp).unwrap()],
            None,
        )
        .unwrap();
        let ir = lower_bundle(&bundle, None).unwrap();
        let ctrl = Control::unlimited();
        let ctx = CompileCtx {
            ir: &ir,
            state_dir: Some(&tmp.path),
            control: &ctrl,
            no_cache: false,
            no_fsync: true,
            source_freshness: SourceFreshness::Fresh,
        };
        let zero = Rat::from_int(0);
        let one = Rat::from_int(1);
        let var_names = vec!["v_int".to_owned(), "v_pub".to_owned()];
        let leaf_sum = AriadneLocalSummary {
            patch_id: "leaf_0".to_owned(),
            internal_vars: vec![0],
            public_vars: vec![1],
            public_equations: vec![(vec![one], zero.clone())],
            public_inconsistent: false,
            inconsistency_cert: None,
            rec_const: vec![zero.clone()],
            rec_from_z: vec![vec![zero.clone()]],
            internal_kernel_basis: Vec::new(),
            section_verified: true,
        };
        let limits = ShigureLimits::default();
        let ac = AriadneCacheCtx {
            ctx: &ctx,
            var_names: &var_names,
            zero: &zero,
            limits: &limits,
        };
        let mut s1 = SubgraphCacheStats::default();
        let m1 = match synthesize_merge_cached(
            &ac,
            "merge_A",
            std::slice::from_ref(&leaf_sum),
            &[],
            &[1],
            &mut s1,
        ) {
            Ok(v) => v,
            Err(_) => panic!("merge_A must succeed"),
        };
        assert_eq!(m1.patch_id, "merge_A");
        assert_eq!(s1.merge_misses, 1);

        let mut s2 = SubgraphCacheStats::default();
        let m2 = match synthesize_merge_cached(&ac, "merge_B", &[leaf_sum], &[], &[1], &mut s2) {
            Ok(v) => v,
            Err(_) => panic!("merge_B must hit cache"),
        };
        assert_eq!(s2.merge_hits, 1);
        assert_eq!(m2.patch_id, "merge_B");
    }

    #[test]
    fn decode_merge_tree_checked_rejects_corrupted_trees() {
        let var_names = vec!["v0".to_owned(), "v1".to_owned(), "vc".to_owned()];
        let name_to_idx: BTreeMap<&str, usize> = var_names
            .iter()
            .enumerate()
            .map(|(i, s)| (s.as_str(), i))
            .collect();
        let leaf_vars = vec![vec![0, 2], vec![0, 1], vec![1, 2]];
        let cands: BTreeSet<usize> = [2].into_iter().collect();

        // 1. 正常な木はエンコード→デコード往復に成功する
        let good = build_ariadne_merge_tree(&leaf_vars, &cands);
        let good_w = encode_merge_node(&good, &var_names);
        assert!(decode_merge_tree_checked(&good_w, &leaf_vars, &name_to_idx, &cands).is_some());

        // 2. 葉欠落（3 葉中 1 葉のみ）は拒否される
        let partial_leaf = WireJson::obj([
            ("kind", WireJson::Str("leaf".to_owned())),
            ("leaf", WireJson::Nat(0)),
        ]);
        assert!(
            decode_merge_tree_checked(&partial_leaf, &leaf_vars, &name_to_idx, &cands).is_none()
        );

        // 3. 葉重複は拒否される
        let dup_leaf = WireJson::obj([
            ("kind", WireJson::Str("merge".to_owned())),
            ("id", WireJson::Str("m0".to_owned())),
            (
                "children",
                WireJson::Arr(vec![
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(0)),
                    ]),
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(0)),
                    ]),
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(1)),
                    ]),
                ]),
            ),
            (
                "eliminated",
                WireJson::Arr(vec![
                    WireJson::Str("v0".to_owned()),
                    WireJson::Str("v1".to_owned()),
                ]),
            ),
            (
                "public",
                WireJson::Arr(vec![WireJson::Str("vc".to_owned())]),
            ),
        ]);
        assert!(decode_merge_tree_checked(&dup_leaf, &leaf_vars, &name_to_idx, &cands).is_none());

        // 4. 空の children を持つ merge は拒否される
        let empty_merge = WireJson::obj([
            ("kind", WireJson::Str("merge".to_owned())),
            ("id", WireJson::Str("m0".to_owned())),
            ("children", WireJson::Arr(Vec::new())),
            ("eliminated", WireJson::Arr(Vec::new())),
            ("public", WireJson::Arr(Vec::new())),
        ]);
        assert!(
            decode_merge_tree_checked(&empty_merge, &leaf_vars, &name_to_idx, &cands).is_none()
        );

        // 5. 候補変数 vc を消去リストへ入れた不正木は拒否される
        let elim_cand = WireJson::obj([
            ("kind", WireJson::Str("merge".to_owned())),
            ("id", WireJson::Str("m0".to_owned())),
            (
                "children",
                WireJson::Arr(vec![
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(0)),
                    ]),
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(1)),
                    ]),
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(2)),
                    ]),
                ]),
            ),
            (
                "eliminated",
                WireJson::Arr(vec![
                    WireJson::Str("v0".to_owned()),
                    WireJson::Str("v1".to_owned()),
                    WireJson::Str("vc".to_owned()),
                ]),
            ),
            ("public", WireJson::Arr(Vec::new())),
        ]);
        assert!(decode_merge_tree_checked(&elim_cand, &leaf_vars, &name_to_idx, &cands).is_none());

        // 6. 共有非候補変数 v0 を他葉と合流する前に早期消去した破損木は拒否される（R2 Major-3）
        let premature = WireJson::obj([
            ("kind", WireJson::Str("merge".to_owned())),
            ("id", WireJson::Str("m_root".to_owned())),
            (
                "children",
                WireJson::Arr(vec![
                    WireJson::obj([
                        ("kind", WireJson::Str("merge".to_owned())),
                        ("id", WireJson::Str("m_left".to_owned())),
                        (
                            "children",
                            WireJson::Arr(vec![WireJson::obj([
                                ("kind", WireJson::Str("leaf".to_owned())),
                                ("leaf", WireJson::Nat(0)),
                            ])]),
                        ),
                        (
                            "eliminated",
                            WireJson::Arr(vec![WireJson::Str("v0".to_owned())]),
                        ),
                        (
                            "public",
                            WireJson::Arr(vec![WireJson::Str("vc".to_owned())]),
                        ),
                    ]),
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(1)),
                    ]),
                    WireJson::obj([
                        ("kind", WireJson::Str("leaf".to_owned())),
                        ("leaf", WireJson::Nat(2)),
                    ]),
                ]),
            ),
            (
                "eliminated",
                WireJson::Arr(vec![
                    WireJson::Str("v0".to_owned()),
                    WireJson::Str("v1".to_owned()),
                ]),
            ),
            (
                "public",
                WireJson::Arr(vec![WireJson::Str("vc".to_owned())]),
            ),
        ]);
        assert!(decode_merge_tree_checked(&premature, &leaf_vars, &name_to_idx, &cands).is_none());

        // 7. 1 葉時に非候補変数 v0 を根へ残留させた破損木（生 Leaf(0)）は拒否される（R2 Major-3）
        let one_leaf_vars = vec![vec![0, 2]];
        let raw_leaf = WireJson::obj([
            ("kind", WireJson::Str("leaf".to_owned())),
            ("leaf", WireJson::Nat(0)),
        ]);
        assert!(
            decode_merge_tree_checked(&raw_leaf, &one_leaf_vars, &name_to_idx, &cands).is_none()
        );
        // 正常な 1 葉マージ木（v0 を消去し vc のみ公開）は受理される
        let good_one = build_ariadne_merge_tree(&one_leaf_vars, &cands);
        let good_one_w = encode_merge_node(&good_one, &var_names);
        assert!(
            decode_merge_tree_checked(&good_one_w, &one_leaf_vars, &name_to_idx, &cands).is_some()
        );
    }
}
