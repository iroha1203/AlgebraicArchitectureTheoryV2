//! AAT 第9章 §9.4–9.5, §9.7（定理 9.12・系 9.13・命題 9.14・命題 9.15・定理 9.23）:
//! 可逆 protocol 上の holonomy 群・中心化群リフト復元・可換/非可換群切断 $H^2(H, K)$ 判定。

use super::holonomy_h2_abelian::{
    compose_bijs, generate_perm_subgroup, invert_group_table, solve_abelian_h2_cocycle,
    solve_nonabelian_cocycle,
};
use crate::algebra::poly::AlgebraError;
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::limits::ShigureLimits;
use archsig_common::canonical::{Json, JsonObject};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// 可逆 protocol の有向辺 $e: v \to w$ とファイバー間の全単射 $T_e: X_v \xrightarrow{\sim} X_w$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProtocolEdgeSpec {
    pub name: String,
    pub src: usize,
    pub dst: usize,
    pub bijection: Vec<usize>,
}

/// 可視変更群 $G_{\mathrm{vis}}$ のグラフ自己同型生成元 $g$（頂点置換と辺置換）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VisibleSymGenSpec {
    pub name: String,
    pub vertex_perm: Vec<usize>,
    pub edge_perm: Vec<usize>,
}

/// 有限可逆 protocol と可視対称変換族の入力仕様。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReversibleProtocolSpec {
    pub vertices: Vec<String>,
    pub fibers: Vec<Vec<String>>,
    pub edges: Vec<ProtocolEdgeSpec>,
    pub visible_generators: Vec<VisibleSymGenSpec>,
}

/// 各連結成分 $j$ の根 $r_j$ における holonomy 群と中心化群（定理 9.12・系 9.13）。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ComponentHolonomySummary {
    pub component_index: usize,
    pub root_vertex: String,
    pub vertices: Vec<String>,
    pub holonomy_order: usize,
    pub centralizer_order: usize,
}

/// 可視対称元 $g \in H$ の個別内部持ち上げ $a \in \mathrm{Lift}(g)$。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiftedElementWitness {
    pub element_word: String,
    pub vertex_maps: Vec<Vec<usize>>,
    pub comm_verified: bool,
}

/// 群切断（合成整合な持ち上げ準同型 $s: H \to G_{\mathrm{chg}}$）の判定結果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GroupSectionStatus {
    /// すべての合成・往復が恒等に戻る一貫した持ち上げ切断が存在。
    SplitExists {
        section_witnesses: Vec<LiftedElementWitness>,
        h0_order: Option<usize>,
        h1_order: Option<usize>,
        cocycle_method: String,
    },
    /// 可視変換自体に個別持ち上げが存在しない。
    IndividualLiftFailed {
        failing_element: String,
        component_index: usize,
        detail: String,
    },
    /// 個別持ち上げはすべて存在するが群切断障害（$[c] \ne 0 \in H^2(H, K)$）により往復でズレる。
    H2Obstruction {
        failing_pair: (String, String),
        failing_word: Vec<String>,
        cocycle_value_id: String,
        cocycle_method: String,
        detail: String,
    },
    /// 計算上限等の理由で判定不能。
    Undetermined { detail: String },
}

/// Holonomy 中心化群・$H^2(H, K)$ 大域整合解析報告書。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HolonomyH2Report {
    pub component_summaries: Vec<ComponentHolonomySummary>,
    pub visible_group_order: usize,
    pub vertical_group_order: usize,
    pub vertical_group_abelian: bool,
    pub all_elements_liftable: bool,
    pub lifted_witnesses: Vec<LiftedElementWitness>,
    pub section_status: GroupSectionStatus,
    pub verified: bool,
    pub math_clauses: Vec<MathClause>,
}

impl HolonomyH2Report {
    pub fn is_obstructed(&self) -> bool {
        matches!(
            self.section_status,
            GroupSectionStatus::H2Obstruction { .. } | GroupSectionStatus::IndividualLiftFailed { .. }
        )
    }

    pub fn to_json(&self) -> Json {
        let mut obj = JsonObject::from([
            (
                "visible_group_order".into(),
                Json::Nat(self.visible_group_order as u64),
            ),
            (
                "vertical_group_order".into(),
                Json::Nat(self.vertical_group_order as u64),
            ),
            (
                "vertical_group_abelian".into(),
                Json::Bool(self.vertical_group_abelian),
            ),
            (
                "all_elements_liftable".into(),
                Json::Bool(self.all_elements_liftable),
            ),
            (
                "components".into(),
                Json::Arr(
                    self.component_summaries
                        .iter()
                        .map(|c| {
                            Json::obj([
                                ("component_index", Json::Nat(c.component_index as u64)),
                                ("root_vertex", Json::str(&c.root_vertex)),
                                (
                                    "vertices",
                                    Json::Arr(c.vertices.iter().map(Json::str).collect()),
                                ),
                                ("holonomy_order", Json::Nat(c.holonomy_order as u64)),
                                ("centralizer_order", Json::Nat(c.centralizer_order as u64)),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("verified".into(), Json::Bool(self.verified)),
            (
                "clauses".into(),
                Json::Arr(
                    self.math_clauses
                        .iter()
                        .map(|c| Json::str(c.stable_id()))
                        .collect(),
                ),
            ),
        ]);
        match &self.section_status {
            GroupSectionStatus::SplitExists {
                h0_order,
                h1_order,
                cocycle_method,
                ..
            } => {
                obj.insert("status".into(), Json::str("split_exists"));
                obj.insert("cocycle_method".into(), Json::str(cocycle_method));
                if let Some(h0) = h0_order {
                    obj.insert("h0_order".into(), Json::Nat(*h0 as u64));
                }
                if let Some(h1) = h1_order {
                    obj.insert("h1_order".into(), Json::Nat(*h1 as u64));
                }
            }
            GroupSectionStatus::IndividualLiftFailed {
                failing_element,
                component_index,
                detail,
            } => {
                obj.insert("status".into(), Json::str("individual_lift_failed"));
                obj.insert("failing_element".into(), Json::str(failing_element));
                obj.insert("component_index".into(), Json::Nat(*component_index as u64));
                obj.insert("detail".into(), Json::str(detail));
            }
            GroupSectionStatus::H2Obstruction {
                failing_pair,
                failing_word,
                cocycle_value_id,
                cocycle_method,
                detail,
            } => {
                obj.insert("status".into(), Json::str("h2_obstruction"));
                obj.insert(
                    "failing_pair".into(),
                    Json::Arr(vec![
                        Json::str(&failing_pair.0),
                        Json::str(&failing_pair.1),
                    ]),
                );
                obj.insert(
                    "failing_word".into(),
                    Json::Arr(failing_word.iter().map(Json::str).collect()),
                );
                obj.insert("cocycle_value_id".into(), Json::str(cocycle_value_id));
                obj.insert("cocycle_method".into(), Json::str(cocycle_method));
                obj.insert("detail".into(), Json::str(detail));
            }
            GroupSectionStatus::Undetermined { detail } => {
                obj.insert("status".into(), Json::str("undetermined"));
                obj.insert("detail".into(), Json::str(detail));
            }
        }
        Json::Obj(obj)
    }
}

#[derive(Clone, Copy)]
struct StepRef {
    edge_idx: usize,
    forward: bool,
}

/// 可逆 protocol と可視対称生成元から holonomy 群・垂直変更群 $K$・$H^2(H, K)$ 障害を厳密判定する。
pub fn analyze_holonomy_and_h2(
    spec: &ReversibleProtocolSpec,
    limits: &ShigureLimits,
) -> Result<HolonomyH2Report, AlgebraError> {
    validate_protocol_spec(spec)?;
    let nv = spec.vertices.len();
    let ne = spec.edges.len();

    // 1. 可視群 H の生成と積表構成
    let (h_elems, h_words, h_mult, h_gen_indices) = generate_visible_group(spec, limits)?;
    let h_len = h_elems.len();

    // 2. 連結成分分解と根 r_j・全域木経路 p_v の決定
    let edge_invs: Vec<Vec<usize>> = spec
        .edges
        .iter()
        .map(|e| invert_perm(&e.bijection))
        .collect();
    let components = find_components(nv, &spec.edges);
    let mut comp_of_v = vec![0usize; nv];
    let mut tree_paths: Vec<Vec<StepRef>> = vec![Vec::new(); nv];
    let mut roots = Vec::with_capacity(components.len());
    for (ci, comp_verts) in components.iter().enumerate() {
        let root = comp_verts[0];
        roots.push(root);
        let mut seen = BTreeSet::from([root]);
        let mut queue = VecDeque::from([root]);
        comp_of_v[root] = ci;
        while let Some(v) = queue.pop_front() {
            for (ei, e) in spec.edges.iter().enumerate() {
                let (next, forward) = if e.src == v {
                    (e.dst, true)
                } else if e.dst == v {
                    (e.src, false)
                } else {
                    continue;
                };
                if seen.insert(next) {
                    comp_of_v[next] = ci;
                    let mut path = tree_paths[v].clone();
                    path.push(StepRef {
                        edge_idx: ei,
                        forward,
                    });
                    tree_paths[next] = path;
                    queue.push_back(next);
                }
            }
        }
    }

    // 各成分 j の holonomy 生成元 L_e = P_w^{-1} T_e P_v と中心化群 C_j
    let mut comp_summaries = Vec::with_capacity(components.len());
    let mut comp_hol_gens: Vec<Vec<(usize, Vec<usize>)>> = Vec::with_capacity(components.len());
    let mut comp_centralizers: Vec<Vec<Vec<usize>>> = Vec::with_capacity(components.len());

    for (ci, comp_verts) in components.iter().enumerate() {
        let root = roots[ci];
        let fsize = spec.fibers[root].len();
        let mut l_gens = Vec::new();
        for (ei, e) in spec.edges.iter().enumerate() {
            if comp_of_v[e.src] != ci {
                continue;
            }
            let pv = eval_path(spec, &edge_invs, fsize, &tree_paths[e.src]);
            let pw = eval_path(spec, &edge_invs, fsize, &tree_paths[e.dst]);
            let pw_inv = invert_perm(&pw);
            let l_e = compose_bijs(&[&pw_inv, &e.bijection, &pv]);
            l_gens.push((ei, l_e));
        }
        let hol_gens_only: Vec<Vec<usize>> = l_gens.iter().map(|(_, p)| p.clone()).collect();
        let hol_group = generate_perm_subgroup(fsize, &hol_gens_only, limits.max_enum_points)?;
        let cent = compute_centralizer(fsize, &hol_gens_only, limits)?;
        comp_summaries.push(ComponentHolonomySummary {
            component_index: ci,
            root_vertex: spec.vertices[root].clone(),
            vertices: comp_verts.iter().map(|&v| spec.vertices[v].clone()).collect(),
            holonomy_order: hol_group.len(),
            centralizer_order: cent.len(),
        });
        comp_hol_gens.push(l_gens);
        comp_centralizers.push(cent);
    }

    // 垂直変更群 K = \prod_j C_j（id は先頭 0）
    let (k_elems, k_mult, k_abelian) = build_product_vertical_group(&comp_centralizers, limits)?;
    let k_inv = invert_group_table(&k_mult);

    // 3. 定理 9.12: 各 g \in H の根共役方程式 b_j L_e = L_e^g b_j の解と個別持ち上げ復元
    let mut base_lifts: Vec<Vec<Vec<usize>>> = Vec::with_capacity(h_len);
    let mut lifted_witnesses = Vec::with_capacity(h_len);
    for g_idx in 0..h_len {
        check_cancelled("holonomy_lift_elements")?;
        if g_idx == 0 {
            let id_maps: Vec<Vec<usize>> = (0..nv)
                .map(|v| (0..spec.fibers[v].len()).collect())
                .collect();
            lifted_witnesses.push(LiftedElementWitness {
                element_word: h_words[0].clone(),
                vertex_maps: id_maps.clone(),
                comm_verified: true,
            });
            base_lifts.push(id_maps);
            continue;
        }
        let g = &h_elems[g_idx];
        let mut root_b_per_comp = Vec::with_capacity(components.len());
        for ci in 0..components.len() {
            let src_root = roots[ci];
            let dst_root = g.0[src_root];
            let dst_comp = comp_of_v[dst_root];
            let l_pairs: Vec<(Vec<usize>, Vec<usize>)> = comp_hol_gens[ci]
                .iter()
                .map(|&(ei, ref l_e)| {
                    let e = &spec.edges[ei];
                    let ge = g.1[ei];
                    let t_ge = &spec.edges[ge].bijection;
                    let gpv: Vec<StepRef> = tree_paths[e.src]
                        .iter()
                        .map(|s| StepRef {
                            edge_idx: g.1[s.edge_idx],
                            forward: s.forward,
                        })
                        .collect();
                    let gpw: Vec<StepRef> = tree_paths[e.dst]
                        .iter()
                        .map(|s| StepRef {
                            edge_idx: g.1[s.edge_idx],
                            forward: s.forward,
                        })
                        .collect();
                    let t_gpv = eval_path(
                        spec,
                        &edge_invs,
                        spec.fibers[dst_root].len(),
                        &gpv,
                    );
                    let t_gpw = eval_path(
                        spec,
                        &edge_invs,
                        spec.fibers[dst_root].len(),
                        &gpw,
                    );
                    let l_e_g = compose_bijs(&[&invert_perm(&t_gpw), t_ge, &t_gpv]);
                    (l_e.clone(), l_e_g)
                })
                .collect();
            let _ = dst_comp;
            let Some(bj) = find_conjugating_bijection(
                spec.fibers[src_root].len(),
                spec.fibers[dst_root].len(),
                &l_pairs,
                limits,
            )?
            else {
                return Ok(HolonomyH2Report {
                    component_summaries: comp_summaries,
                    visible_group_order: h_len,
                    vertical_group_order: k_elems.len(),
                    vertical_group_abelian: k_abelian,
                    all_elements_liftable: false,
                    lifted_witnesses,
                    section_status: GroupSectionStatus::IndividualLiftFailed {
                        failing_element: h_words[g_idx].clone(),
                        component_index: ci,
                        detail: format!(
                            "visible transformation `{}` fails root holonomy conjugacy on component {ci}",
                            h_words[g_idx]
                        ),
                    },
                    verified: true,
                    math_clauses: vec![MathClause::AatCh9Thm9Dot12, MathClause::AatCh9Cor9Dot13],
                });
            };
            root_b_per_comp.push(bj);
        }

        // Eq (9.10): a_v = T_{g p_v} b_j P_v^{-1}
        let mut a_maps = vec![Vec::new(); nv];
        for v in 0..nv {
            let ci = comp_of_v[v];
            let src_root = roots[ci];
            let pv = eval_path(spec, &edge_invs, spec.fibers[src_root].len(), &tree_paths[v]);
            let gpv: Vec<StepRef> = tree_paths[v]
                .iter()
                .map(|s| StepRef {
                    edge_idx: g.1[s.edge_idx],
                    forward: s.forward,
                })
                .collect();
            let dst_root = g.0[src_root];
            let t_gpv = eval_path(spec, &edge_invs, spec.fibers[dst_root].len(), &gpv);
            a_maps[v] = compose_bijs(&[&t_gpv, &root_b_per_comp[ci], &invert_perm(&pv)]);
        }
        let comm_ok = verify_lift_commutes(spec, &h_elems[g_idx].0, &h_elems[g_idx].1, &a_maps);
        if !comm_ok {
            return Err(AlgebraError::OutOfScope {
                detail: "reconstructed lift failed edge commutativity verification".to_owned(),
            });
        }
        lifted_witnesses.push(LiftedElementWitness {
            element_word: h_words[g_idx].clone(),
            vertex_maps: a_maps.clone(),
            comm_verified: comm_ok,
        });
        base_lifts.push(a_maps);
    }

    // 4. コサイクル c(g, h) = a_g a_h a_{gh}^{-1} \in K および共役作用 \alpha_g(k) = a_g k a_g^{-1}
    let lift_to_k_idx = |maps: &[Vec<usize>]| -> Option<usize> {
        let root_tuple: Vec<Vec<usize>> = roots.iter().map(|&r| maps[r].clone()).collect();
        k_elems.iter().position(|kt| kt == &root_tuple)
    };
    let mul_lift = |(g1, m1): (usize, &[Vec<usize>]),
                    (g2, m2): (usize, &[Vec<usize>])|
     -> (usize, Vec<Vec<usize>>) {
        let g12 = h_mult[g1][g2];
        let g2v = &h_elems[g2].0;
        let m12 = (0..nv)
            .map(|v| compose_bijs(&[&m1[g2v[v]], &m2[v]]))
            .collect();
        (g12, m12)
    };
    let inv_lift = |g_idx: usize, m: &[Vec<usize>]| -> (usize, Vec<Vec<usize>>) {
        let ginv = (0..h_len)
            .find(|&gi| h_mult[g_idx][gi] == 0)
            .unwrap_or(0);
        let gv_inv = &h_elems[ginv].0;
        let minv = (0..nv).map(|v| invert_perm(&m[gv_inv[v]])).collect();
        (ginv, minv)
    };

    let mut cocycle = vec![vec![0usize; h_len]; h_len];
    for g in 0..h_len {
        for h in 0..h_len {
            let (gh, agh) = mul_lift((g, &base_lifts[g]), (h, &base_lifts[h]));
            let (gh_inv, inv_gh) = inv_lift(gh, &base_lifts[gh]);
            let (rem_h, diff) = mul_lift((gh, &agh), (gh_inv, &inv_gh));
            debug_assert_eq!(rem_h, 0);
            cocycle[g][h] = lift_to_k_idx(&diff).ok_or_else(|| AlgebraError::OutOfScope {
                detail: "cocycle element escaped vertical group K".to_owned(),
            })?;
        }
    }

    let k_lift_maps: Vec<Vec<Vec<usize>>> = k_elems
        .iter()
        .map(|root_tuple| {
            (0..nv)
                .map(|v| {
                    let ci = comp_of_v[v];
                    let src_root = roots[ci];
                    let pv = eval_path(spec, &edge_invs, spec.fibers[src_root].len(), &tree_paths[v]);
                    compose_bijs(&[&pv, &root_tuple[ci], &invert_perm(&pv)])
                })
                .collect()
        })
        .collect();

    let mut alpha = vec![vec![0usize; k_elems.len()]; h_len];
    for g in 0..h_len {
        let (g_inv, inv_ag) = inv_lift(g, &base_lifts[g]);
        for (ki, k_maps) in k_lift_maps.iter().enumerate() {
            let (inner_h, inner) = mul_lift((0, k_maps), (g_inv, &inv_ag));
            let (conj_h, conj) = mul_lift((g, &base_lifts[g]), (inner_h, &inner));
            debug_assert_eq!(conj_h, 0);
            alpha[g][ki] = lift_to_k_idx(&conj).ok_or_else(|| AlgebraError::OutOfScope {
                detail: "conjugation escaped vertical group K".to_owned(),
            })?;
        }
    }

    // 5. 定理 9.23（可換核 Z-SNF / 非可換核直接探索）
    let cocycle_res = if k_abelian {
        solve_abelian_h2_cocycle(&h_mult, &k_mult, &alpha, &cocycle, &h_gen_indices, limits)?
    } else {
        solve_nonabelian_cocycle(&h_mult, &k_mult, &k_inv, &alpha, &cocycle, limits)?
    };

    let _ = ne;
    let mut clauses = vec![MathClause::AatCh9Thm9Dot12, MathClause::AatCh9Cor9Dot13];
    if k_abelian {
        clauses.push(MathClause::AatCh9Thm9Dot23);
    }

    if cocycle_res.exists {
        let mut section_witnesses = Vec::with_capacity(h_len);
        let mut raw_sections = Vec::with_capacity(h_len);
        for g in 0..h_len {
            let b_maps = &k_lift_maps[cocycle_res.section_lifts[g]];
            let (_, s_g) = mul_lift((0, b_maps), (g, &base_lifts[g]));
            let comm_ok = verify_lift_commutes(spec, &h_elems[g].0, &h_elems[g].1, &s_g);
            raw_sections.push(s_g.clone());
            section_witnesses.push(LiftedElementWitness {
                element_word: h_words[g].clone(),
                vertex_maps: s_g,
                comm_verified: comm_ok,
            });
        }
        let all_comm = section_witnesses.iter().all(|w| w.comm_verified);
        let homo_ok = (0..h_len).all(|g| {
            (0..h_len).all(|h| {
                let gh = h_mult[g][h];
                let (_, prod) = mul_lift((g, &raw_sections[g]), (h, &raw_sections[h]));
                prod == raw_sections[gh]
            })
        });
        return Ok(HolonomyH2Report {
            component_summaries: comp_summaries,
            visible_group_order: h_len,
            vertical_group_order: k_elems.len(),
            vertical_group_abelian: k_abelian,
            all_elements_liftable: true,
            lifted_witnesses,
            section_status: GroupSectionStatus::SplitExists {
                section_witnesses,
                h0_order: cocycle_res.h0_order,
                h1_order: cocycle_res.h1_order,
                cocycle_method: cocycle_res.method.to_owned(),
            },
            verified: all_comm && homo_ok,
            math_clauses: clauses,
        });
    }

    // 不成立時は往復失敗対 (g, h)（特に g == h で c(g, g) != 1 を優先）を特定
    let failing = (1..h_len)
        .find(|&g| h_mult[g][g] == 0 && cocycle[g][g] != 0)
        .map(|g| (g, g))
        .or_else(|| {
            (1..h_len)
                .flat_map(|g| (1..h_len).map(move |h| (g, h)))
                .find(|&(g, h)| cocycle[g][h] != 0)
        })
        .unwrap_or((1, 1.min(h_len - 1)));
    let f_word = vec![h_words[failing.0].clone(), h_words[failing.1].clone()];
    Ok(HolonomyH2Report {
        component_summaries: comp_summaries,
        visible_group_order: h_len,
        vertical_group_order: k_elems.len(),
        vertical_group_abelian: k_abelian,
        all_elements_liftable: true,
        lifted_witnesses,
        section_status: GroupSectionStatus::H2Obstruction {
            failing_pair: (h_words[failing.0].clone(), h_words[failing.1].clone()),
            failing_word: f_word,
            cocycle_value_id: format!("k_{}", cocycle[failing.0][failing.1]),
            cocycle_method: cocycle_res.method.to_owned(),
            detail: format!(
                "individual symmetry lifts exist, but H^2(H, K) obstruction prevents composing `{}` then `{}` back consistently",
                h_words[failing.0], h_words[failing.1]
            ),
        },
        verified: true,
        math_clauses: clauses,
    })
}

fn validate_protocol_spec(spec: &ReversibleProtocolSpec) -> Result<(), AlgebraError> {
    let nv = spec.vertices.len();
    let ne = spec.edges.len();
    if nv == 0 || spec.fibers.len() != nv {
        return Err(AlgebraError::ArityMismatch {
            expected: nv,
            actual: spec.fibers.len(),
        });
    }
    for (vi, f) in spec.fibers.iter().enumerate() {
        if f.is_empty() {
            return Err(AlgebraError::OutOfScope {
                detail: format!("vertex `{}` has empty fiber", spec.vertices[vi]),
            });
        }
    }
    for e in &spec.edges {
        if e.src >= nv || e.dst >= nv {
            return Err(AlgebraError::OutOfScope {
                detail: format!("edge `{}` endpoint out of bounds", e.name),
            });
        }
        let s_len = spec.fibers[e.src].len();
        let d_len = spec.fibers[e.dst].len();
        if s_len != d_len || !is_bijection(&e.bijection, d_len) {
            return Err(AlgebraError::OutOfScope {
                detail: format!("edge `{}` is not a valid fiber bijection", e.name),
            });
        }
    }
    for g in &spec.visible_generators {
        if g.vertex_perm.len() != nv || !is_bijection(&g.vertex_perm, nv) {
            return Err(AlgebraError::OutOfScope {
                detail: format!("visible generator `{}` vertex map is not bijective", g.name),
            });
        }
        if g.edge_perm.len() != ne || !is_bijection(&g.edge_perm, ne) {
            return Err(AlgebraError::OutOfScope {
                detail: format!("visible generator `{}` edge map is not bijective", g.name),
            });
        }
        for (ei, e) in spec.edges.iter().enumerate() {
            let ge = &spec.edges[g.edge_perm[ei]];
            if ge.src != g.vertex_perm[e.src] || ge.dst != g.vertex_perm[e.dst] {
                return Err(AlgebraError::OutOfScope {
                    detail: format!("visible generator `{}` breaks graph incidence", g.name),
                });
            }
        }
    }
    Ok(())
}

type VisibleGroup = (Vec<(Vec<usize>, Vec<usize>)>, Vec<String>, Vec<Vec<usize>>, Vec<usize>);

fn generate_visible_group(
    spec: &ReversibleProtocolSpec,
    limits: &ShigureLimits,
) -> Result<VisibleGroup, AlgebraError> {
    let nv = spec.vertices.len();
    let ne = spec.edges.len();
    let id = ((0..nv).collect::<Vec<_>>(), (0..ne).collect::<Vec<_>>());
    let mut elems = vec![id.clone()];
    let mut words = vec!["id".to_owned()];
    let mut map: BTreeMap<(Vec<usize>, Vec<usize>), usize> = BTreeMap::from([(id, 0)]);
    let mut q = VecDeque::from([0usize]);
    let mut gen_indices = Vec::new();
    for g in &spec.visible_generators {
        let pair = (g.vertex_perm.clone(), g.edge_perm.clone());
        if let Some(&idx) = map.get(&pair) {
            if idx != 0 && !gen_indices.contains(&idx) {
                gen_indices.push(idx);
            }
            continue;
        }
        let idx = elems.len();
        if idx >= limits.max_enum_points {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: idx as u64,
                detail: "visible symmetry group exceeds max_enum_points".to_owned(),
            });
        }
        elems.push(pair.clone());
        words.push(g.name.clone());
        map.insert(pair, idx);
        gen_indices.push(idx);
        q.push_back(idx);
    }

    while let Some(u) = q.pop_front() {
        check_cancelled("visible_group_closure")?;
        for &gi in &gen_indices {
            for (lhs, rhs, joiner) in [(u, gi, true), (gi, u, false)] {
                let prod = (
                    compose_bijs(&[&elems[lhs].0, &elems[rhs].0]),
                    compose_bijs(&[&elems[lhs].1, &elems[rhs].1]),
                );
                if let std::collections::btree_map::Entry::Vacant(e) = map.entry(prod) {
                    let idx = elems.len();
                    if idx >= limits.max_enum_points {
                        return Err(AlgebraError::ResourceLimitExceeded {
                            limit_name: "max_enum_points".to_owned(),
                            limit: limits.max_enum_points as u64,
                            observed: idx as u64,
                            detail: "visible symmetry group exceeds max_enum_points".to_owned(),
                        });
                    }
                    let w = if lhs == 0 {
                        words[rhs].clone()
                    } else if rhs == 0 {
                        words[lhs].clone()
                    } else if joiner {
                        format!("{};{}", words[rhs], words[lhs])
                    } else {
                        format!("{};{}", words[lhs], words[rhs])
                    };
                    elems.push(e.key().clone());
                    words.push(w);
                    e.insert(idx);
                    q.push_back(idx);
                }
            }
        }
    }

    let n = elems.len();
    let mut mult = vec![vec![0usize; n]; n];
    for a in 0..n {
        for b in 0..n {
            let prod = (
                compose_bijs(&[&elems[a].0, &elems[b].0]),
                compose_bijs(&[&elems[a].1, &elems[b].1]),
            );
            mult[a][b] = map[&prod];
        }
    }
    Ok((elems, words, mult, gen_indices))
}

fn find_components(nv: usize, edges: &[ProtocolEdgeSpec]) -> Vec<Vec<usize>> {
    let mut seen = vec![false; nv];
    let mut comps = Vec::new();
    for start in 0..nv {
        if seen[start] {
            continue;
        }
        let mut comp = Vec::new();
        let mut q = VecDeque::from([start]);
        seen[start] = true;
        while let Some(v) = q.pop_front() {
            comp.push(v);
            for e in edges {
                let next = if e.src == v {
                    e.dst
                } else if e.dst == v {
                    e.src
                } else {
                    continue;
                };
                if !seen[next] {
                    seen[next] = true;
                    q.push_back(next);
                }
            }
        }
        comp.sort_unstable();
        comps.push(comp);
    }
    comps
}

fn eval_path(
    spec: &ReversibleProtocolSpec,
    edge_invs: &[Vec<usize>],
    start_len: usize,
    steps: &[StepRef],
) -> Vec<usize> {
    let mut cur: Vec<usize> = (0..start_len).collect();
    for s in steps {
        let step_map = if s.forward {
            &spec.edges[s.edge_idx].bijection
        } else {
            &edge_invs[s.edge_idx]
        };
        cur = cur.iter().map(|&x| step_map[x]).collect();
    }
    cur
}

fn compute_centralizer(
    fsize: usize,
    gens: &[Vec<usize>],
    limits: &ShigureLimits,
) -> Result<Vec<Vec<usize>>, AlgebraError> {
    let mut out = Vec::new();
    let pairs: Vec<(Vec<usize>, Vec<usize>)> = gens.iter().map(|g| (g.clone(), g.clone())).collect();
    let mut perm = vec![usize::MAX; fsize];
    let mut used = vec![false; fsize];
    let mut steps = 0usize;
    enum_conjugators(
        fsize,
        fsize,
        &pairs,
        0,
        &mut perm,
        &mut used,
        Some(&mut out),
        &mut steps,
        limits,
    )?;
    // Move identity permutation to index 0
    if let Some(id_pos) = out.iter().position(|p| p.iter().enumerate().all(|(i, &v)| i == v))
        && id_pos != 0
    {
        out.swap(0, id_pos);
    }
    Ok(out)
}

fn find_conjugating_bijection(
    src_len: usize,
    dst_len: usize,
    pairs: &[(Vec<usize>, Vec<usize>)],
    limits: &ShigureLimits,
) -> Result<Option<Vec<usize>>, AlgebraError> {
    if src_len != dst_len {
        return Ok(None);
    }
    let mut perm = vec![usize::MAX; src_len];
    let mut used = vec![false; dst_len];
    let mut steps = 0usize;
    enum_conjugators(
        src_len, dst_len, pairs, 0, &mut perm, &mut used, None, &mut steps, limits,
    )
}

#[allow(clippy::too_many_arguments)]
fn enum_conjugators(
    src_len: usize,
    dst_len: usize,
    pairs: &[(Vec<usize>, Vec<usize>)],
    pos: usize,
    perm: &mut [usize],
    used: &mut [bool],
    mut all_out: Option<&mut Vec<Vec<usize>>>,
    steps: &mut usize,
    limits: &ShigureLimits,
) -> Result<Option<Vec<usize>>, AlgebraError> {
    if pos == src_len {
        if let Some(out) = all_out.as_deref_mut() {
            if out.len() >= limits.max_enum_points {
                return Err(AlgebraError::ResourceLimitExceeded {
                    limit_name: "max_enum_points".to_owned(),
                    limit: limits.max_enum_points as u64,
                    observed: (out.len() + 1) as u64,
                    detail: "centralizer size exceeded max_enum_points".to_owned(),
                });
            }
            out.push(perm.to_vec());
            return Ok(None);
        }
        return Ok(Some(perm.to_vec()));
    }
    let step_budget = limits.max_enum_points.saturating_mul(64);
    for cand in 0..dst_len {
        if used[cand] {
            continue;
        }
        *steps += 1;
        if *steps > step_budget {
            return Err(AlgebraError::ResourceLimitExceeded {
                limit_name: "max_enum_points".to_owned(),
                limit: limits.max_enum_points as u64,
                observed: *steps as u64,
                detail: "holonomy conjugator search exceeded step budget".to_owned(),
            });
        }
        if (*steps).is_multiple_of(64) {
            check_cancelled("holonomy_conjugator_search")?;
        }
        perm[pos] = cand;
        used[cand] = true;
        // Incremental check: b(l(x)) == l_g(b(x)) whenever l(x) is already assigned
        let ok = pairs.iter().all(|(la, lb)| {
            for x in 0..=pos {
                let lx = la[x];
                if perm[lx] != usize::MAX && perm[lx] != lb[perm[x]] {
                    return false;
                }
            }
            true
        });
        if ok
            && let Some(found) = enum_conjugators(
                src_len,
                dst_len,
                pairs,
                pos + 1,
                perm,
                used,
                all_out.as_deref_mut(),
                steps,
                limits,
            )?
        {
            return Ok(Some(found));
        }
        used[cand] = false;
        perm[pos] = usize::MAX;
    }
    Ok(None)
}

type VerticalGroupData = (Vec<Vec<Vec<usize>>>, Vec<Vec<usize>>, bool);

fn build_product_vertical_group(
    comp_cents: &[Vec<Vec<usize>>],
    limits: &ShigureLimits,
) -> Result<VerticalGroupData, AlgebraError> {
    let mut k_elems: Vec<Vec<Vec<usize>>> = vec![Vec::new()];
    for cent in comp_cents {
        let mut next = Vec::new();
        for prefix in &k_elems {
            for c in cent {
                if next.len() >= limits.max_enum_points {
                    return Err(AlgebraError::ResourceLimitExceeded {
                        limit_name: "max_enum_points".to_owned(),
                        limit: limits.max_enum_points as u64,
                        observed: (next.len() + 1) as u64,
                        detail: "vertical group K exceeded max_enum_points".to_owned(),
                    });
                }
                let mut np = prefix.clone();
                np.push(c.clone());
                next.push(np);
            }
        }
        k_elems = next;
    }
    let m = k_elems.len();
    let idx_map: BTreeMap<Vec<Vec<usize>>, usize> = k_elems
        .iter()
        .enumerate()
        .map(|(i, v)| (v.clone(), i))
        .collect();
    let mut mult = vec![vec![0usize; m]; m];
    for a in 0..m {
        for b in 0..m {
            let prod: Vec<Vec<usize>> = k_elems[a]
                .iter()
                .zip(&k_elems[b])
                .map(|(pa, pb)| compose_bijs(&[pa, pb]))
                .collect();
            mult[a][b] = idx_map[&prod];
        }
    }
    let abelian = (0..m).all(|a| (a + 1..m).all(|b| mult[a][b] == mult[b][a]));
    Ok((k_elems, mult, abelian))
}

fn verify_lift_commutes(
    spec: &ReversibleProtocolSpec,
    v_perm: &[usize],
    e_perm: &[usize],
    a_maps: &[Vec<usize>],
) -> bool {
    for (ei, e) in spec.edges.iter().enumerate() {
        let ge = &spec.edges[e_perm[ei]];
        if ge.src != v_perm[e.src] || ge.dst != v_perm[e.dst] {
            return false;
        }
        let lhs = compose_bijs(&[&a_maps[e.dst], &e.bijection]);
        let rhs = compose_bijs(&[&ge.bijection, &a_maps[e.src]]);
        if lhs != rhs {
            return false;
        }
    }
    true
}

fn invert_perm(p: &[usize]) -> Vec<usize> {
    let mut inv = vec![0usize; p.len()];
    for (i, &v) in p.iter().enumerate() {
        inv[v] = i;
    }
    inv
}

fn is_bijection(p: &[usize], expected_len: usize) -> bool {
    if p.len() != expected_len {
        return false;
    }
    let mut seen = vec![false; expected_len];
    for &v in p {
        if v >= expected_len || seen[v] {
            return false;
        }
        seen[v] = true;
    }
    true
}
