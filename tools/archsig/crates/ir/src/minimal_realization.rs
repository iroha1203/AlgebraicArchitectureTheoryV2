//! Group E (E3 — 定理 23.9 / 23.10): `plan-obs --from-trace` が復元した最小線形実現
//! （Hankel モデル）のハンドル永続化フォーマット・検証付きデコーダ。
//!
//! `archsig-compiler`・`archsig-tla`・`archsig-cli`（`record --on`）の 3 層で共有する単一ソース定義。

use crate::codes::Verdict;
use crate::error::{IrError, IrResult};
use crate::json_wire::{WireJson, WireJsonExt};
use crate::store::{HandleRef, LoadedHandle, load_evidence, load_handle_checked};
use std::collections::BTreeMap;
use std::path::Path;

/// 永続化済み 1 sort 分の最小線形実現 $(B_s, C_s)$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PersistedRealizationSort {
    pub sort: String,
    pub state_dim: usize,
    pub hankel_rank: usize,
    /// `state_dim × input_dim` 行列（単一入力なら列 0 が初期状態 $x_0$）。
    pub input_matrix: Vec<Vec<String>>,
    /// `output_dim × state_dim` 行列（観測出力 $y = C x$）。
    pub output_matrix: Vec<Vec<String>>,
    /// 状態座標名（対象エンティティのスカラーフィールド数と一致すればフィールド名、それ以外は `x0, x1, ...`）。
    pub state_var_names: Vec<String>,
}

/// 永続化済み 1 操作分の線形遷移行列 $A_o$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PersistedRealizationOp {
    pub op: String,
    pub src: String,
    pub dst: String,
    /// `dst_dim × src_dim` 行列（次状態 $x' = A_o x$）。
    pub matrix: Vec<Vec<String>>,
}

/// `certificates["minimal_realization"]` に保存される最小実現ハンドルのペイロード。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PersistedMinimalRealization {
    pub trace_id: String,
    pub coeff_domain: String,
    pub sorts: Vec<PersistedRealizationSort>,
    pub ops: Vec<PersistedRealizationOp>,
    pub max_word_length_checked: usize,
    pub verified: bool,
}

fn encode_str_matrix(mat: &[Vec<String>]) -> WireJson {
    WireJson::Arr(
        mat.iter()
            .map(|r| WireJson::Arr(r.iter().cloned().map(WireJson::Str).collect()))
            .collect(),
    )
}

fn decode_str_matrix(val: &WireJson, ctx: &str) -> IrResult<Vec<Vec<String>>> {
    let rows = val.as_arr(ctx)?;
    let mut out = Vec::with_capacity(rows.len());
    for (ri, r) in rows.iter().enumerate() {
        let cols = r.as_arr(&format!("{ctx}[{ri}]"))?;
        let mut row = Vec::with_capacity(cols.len());
        for (ci, c) in cols.iter().enumerate() {
            row.push(c.as_str(&format!("{ctx}[{ri}][{ci}]"))?.to_owned());
        }
        out.push(row);
    }
    Ok(out)
}

impl PersistedMinimalRealization {
    pub fn to_wire_json(&self) -> WireJson {
        let sorts_wire = WireJson::Arr(
            self.sorts
                .iter()
                .map(|s| {
                    WireJson::obj([
                        ("sort", WireJson::Str(s.sort.clone())),
                        ("state_dim", WireJson::Nat(s.state_dim as u64)),
                        ("hankel_rank", WireJson::Nat(s.hankel_rank as u64)),
                        ("input_matrix", encode_str_matrix(&s.input_matrix)),
                        ("output_matrix", encode_str_matrix(&s.output_matrix)),
                        (
                            "state_var_names",
                            WireJson::Arr(
                                s.state_var_names
                                    .iter()
                                    .cloned()
                                    .map(WireJson::Str)
                                    .collect(),
                            ),
                        ),
                    ])
                })
                .collect(),
        );
        let ops_wire = WireJson::Arr(
            self.ops
                .iter()
                .map(|o| {
                    WireJson::obj([
                        ("op", WireJson::Str(o.op.clone())),
                        ("src", WireJson::Str(o.src.clone())),
                        ("dst", WireJson::Str(o.dst.clone())),
                        ("matrix", encode_str_matrix(&o.matrix)),
                    ])
                })
                .collect(),
        );
        WireJson::obj([
            (
                "kind",
                WireJson::Str("hankel_minimal_realization".to_owned()),
            ),
            (
                "theorem",
                WireJson::Str("SHIGURE_Thm_23.9_23.10".to_owned()),
            ),
            ("trace_id", WireJson::Str(self.trace_id.clone())),
            ("coeff_domain", WireJson::Str(self.coeff_domain.clone())),
            ("sorts", sorts_wire),
            ("ops", ops_wire),
            (
                "max_word_length_checked",
                WireJson::Nat(self.max_word_length_checked as u64),
            ),
            ("verified", WireJson::Bool(self.verified)),
        ])
    }

    pub fn from_wire_json(val: &WireJson) -> IrResult<Self> {
        let obj = val.as_obj("minimal_realization")?;
        let kind = obj
            .get("kind")
            .ok_or_else(|| {
                IrError::invalid("invalid_handle", "minimal_realization missing `kind`")
            })?
            .as_str("minimal_realization.kind")?;
        if kind != "hankel_minimal_realization" {
            return Err(IrError::invalid(
                "invalid_handle",
                format!("unexpected minimal_realization kind `{kind}`"),
            ));
        }
        let trace_id = obj
            .get("trace_id")
            .ok_or_else(|| {
                IrError::invalid("invalid_handle", "minimal_realization missing `trace_id`")
            })?
            .as_str("minimal_realization.trace_id")?
            .to_owned();
        let coeff_domain = obj
            .get("coeff_domain")
            .ok_or_else(|| {
                IrError::invalid(
                    "invalid_handle",
                    "minimal_realization missing `coeff_domain`",
                )
            })?
            .as_str("minimal_realization.coeff_domain")?
            .to_owned();
        let max_word_length_checked = obj
            .get("max_word_length_checked")
            .and_then(|v| v.as_u64("minimal_realization.max_word_length_checked").ok())
            .unwrap_or(0) as usize;
        let verified = obj
            .get("verified")
            .and_then(|v| v.as_bool("minimal_realization.verified").ok())
            .unwrap_or(false);

        let sorts_arr = obj
            .get("sorts")
            .ok_or_else(|| {
                IrError::invalid("invalid_handle", "minimal_realization missing `sorts`")
            })?
            .as_arr("minimal_realization.sorts")?;
        let mut sorts = Vec::with_capacity(sorts_arr.len());
        let mut dim_by_sort: BTreeMap<String, usize> = BTreeMap::new();
        for (i, s_val) in sorts_arr.iter().enumerate() {
            let so = s_val.as_obj(&format!("minimal_realization.sorts[{i}]"))?;
            let sort = so
                .get("sort")
                .ok_or_else(|| IrError::invalid("invalid_handle", "sort missing `sort`"))?
                .as_str("sort")?
                .to_owned();
            let state_dim = so
                .get("state_dim")
                .ok_or_else(|| IrError::invalid("invalid_handle", "sort missing `state_dim`"))?
                .as_u64("state_dim")? as usize;
            let hankel_rank = so
                .get("hankel_rank")
                .ok_or_else(|| IrError::invalid("invalid_handle", "sort missing `hankel_rank`"))?
                .as_u64("hankel_rank")? as usize;
            let input_matrix = decode_str_matrix(
                so.get("input_matrix").ok_or_else(|| {
                    IrError::invalid("invalid_handle", "sort missing `input_matrix`")
                })?,
                "input_matrix",
            )?;
            let output_matrix = decode_str_matrix(
                so.get("output_matrix").ok_or_else(|| {
                    IrError::invalid("invalid_handle", "sort missing `output_matrix`")
                })?,
                "output_matrix",
            )?;
            let state_var_names: Vec<String> = so
                .get("state_var_names")
                .map(|v| {
                    v.as_arr("state_var_names").and_then(|arr| {
                        arr.iter()
                            .enumerate()
                            .map(|(j, x)| {
                                x.as_str(&format!("state_var_names[{j}]"))
                                    .map(ToOwned::to_owned)
                            })
                            .collect::<IrResult<Vec<_>>>()
                    })
                })
                .transpose()?
                .unwrap_or_else(|| (0..state_dim).map(|k| format!("x{k}")).collect());
            if input_matrix.len() != state_dim {
                return Err(IrError::invalid(
                    "invalid_handle",
                    format!(
                        "minimal_realization sort `{sort}` input_matrix rows {} != state_dim {state_dim}",
                        input_matrix.len()
                    ),
                ));
            }
            if state_var_names.len() != state_dim {
                return Err(IrError::invalid(
                    "invalid_handle",
                    format!(
                        "minimal_realization sort `{sort}` state_var_names len {} != state_dim {state_dim}",
                        state_var_names.len()
                    ),
                ));
            }
            for row in &output_matrix {
                if row.len() != state_dim {
                    return Err(IrError::invalid(
                        "invalid_handle",
                        format!(
                            "minimal_realization sort `{sort}` output_matrix cols {} != state_dim {state_dim}",
                            row.len()
                        ),
                    ));
                }
            }
            dim_by_sort.insert(sort.clone(), state_dim);
            sorts.push(PersistedRealizationSort {
                sort,
                state_dim,
                hankel_rank,
                input_matrix,
                output_matrix,
                state_var_names,
            });
        }

        let ops_arr = obj
            .get("ops")
            .ok_or_else(|| IrError::invalid("invalid_handle", "minimal_realization missing `ops`"))?
            .as_arr("minimal_realization.ops")?;
        let mut ops = Vec::with_capacity(ops_arr.len());
        for (i, o_val) in ops_arr.iter().enumerate() {
            let oo = o_val.as_obj(&format!("minimal_realization.ops[{i}]"))?;
            let op = oo
                .get("op")
                .ok_or_else(|| IrError::invalid("invalid_handle", "op missing `op`"))?
                .as_str("op")?
                .to_owned();
            let src = oo
                .get("src")
                .ok_or_else(|| IrError::invalid("invalid_handle", "op missing `src`"))?
                .as_str("src")?
                .to_owned();
            let dst = oo
                .get("dst")
                .ok_or_else(|| IrError::invalid("invalid_handle", "op missing `dst`"))?
                .as_str("dst")?
                .to_owned();
            let matrix = decode_str_matrix(
                oo.get("matrix")
                    .ok_or_else(|| IrError::invalid("invalid_handle", "op missing `matrix`"))?,
                "op.matrix",
            )?;
            let src_dim = dim_by_sort.get(&src).copied().ok_or_else(|| {
                IrError::invalid(
                    "invalid_handle",
                    format!("minimal_realization op `{op}` references unknown src sort `{src}`"),
                )
            })?;
            let dst_dim = dim_by_sort.get(&dst).copied().ok_or_else(|| {
                IrError::invalid(
                    "invalid_handle",
                    format!("minimal_realization op `{op}` references unknown dst sort `{dst}`"),
                )
            })?;
            if matrix.len() != dst_dim || matrix.iter().any(|r| r.len() != src_dim) {
                return Err(IrError::invalid(
                    "invalid_handle",
                    format!(
                        "minimal_realization op `{op}` matrix shape does not match {dst_dim}x{src_dim}"
                    ),
                ));
            }
            ops.push(PersistedRealizationOp {
                op,
                src,
                dst,
                matrix,
            });
        }

        Ok(Self {
            trace_id,
            coeff_domain,
            sorts,
            ops,
            max_word_length_checked,
            verified,
        })
    }
}

/// 既にロード済みのハンドルが `plan-obs --from-trace` の検証済み最小実現ハンドルであれば復元して返す。
///
/// - ハンドルが `plan-obs` 以外の場合は `Ok(None)`（通常の candidate overlay ハンドルとして処理可能）。
/// - `plan-obs` ハンドルだが `verdict != Established` または `minimal_realization` が未検証の場合は
///   fail-closed エラーを返す。
pub fn try_extract_minimal_realization(
    state_dir: &Path,
    loaded: &LoadedHandle,
    href: &HandleRef,
) -> IrResult<Option<PersistedMinimalRealization>> {
    if loaded.stored.command != "plan-obs" {
        return Ok(None);
    }
    let ev = load_evidence(state_dir, &href.handle)?;
    let Some(cert) = ev.certificates.get("minimal_realization") else {
        // `plan-obs --from-trace` 由来なのに `minimal_realization` が無い（未検証・Refuted・Undetermined）なら fail-closed
        let is_from_trace = ev
            .inputs
            .as_obj("evidence.inputs")
            .ok()
            .and_then(|o| o.get("trace"))
            .is_some();
        if is_from_trace {
            return Err(IrError::invalid(
                "unverified_realization_handle",
                format!(
                    "handle `{}` from `plan-obs --from-trace` has verdict `{}` and no verified minimal realization",
                    href.handle,
                    loaded.stored.envelope.verdict.as_str()
                ),
            ));
        }
        return Ok(None);
    };
    if loaded.stored.envelope.verdict != Verdict::Established {
        return Err(IrError::invalid(
            "unverified_realization_handle",
            format!(
                "minimal realization handle `{}` has verdict `{}` (expected `established`)",
                href.handle,
                loaded.stored.envelope.verdict.as_str()
            ),
        ));
    }
    if let Some(idx) = href.candidate_index
        && idx != 0
    {
        return Err(IrError::usage(
            "candidate_out_of_range",
            format!(
                "minimal realization handle `{}` only supports index #0, got #{idx}",
                href.handle
            ),
        ));
    }
    let mr = PersistedMinimalRealization::from_wire_json(cert)?;
    if !mr.verified {
        return Err(IrError::invalid(
            "unverified_realization_handle",
            format!(
                "minimal realization handle `{}` failed independent reevaluation (`verified=false`)",
                href.handle
            ),
        ));
    }
    Ok(Some(mr))
}

/// 生の `--on <handle>` 文字列から陳腐化検査つきで最小実現ハンドルを試行ロードする。
pub fn load_minimal_realization_opt(
    state_dir: &Path,
    raw_href: &str,
    current_ir_digest: &str,
) -> IrResult<(HandleRef, LoadedHandle, Option<PersistedMinimalRealization>)> {
    let href = HandleRef::parse(raw_href)?;
    let loaded = load_handle_checked(state_dir, &href, current_ir_digest)?;
    let mr = try_extract_minimal_realization(state_dir, &loaded, &href)?;
    Ok((href, loaded, mr))
}
