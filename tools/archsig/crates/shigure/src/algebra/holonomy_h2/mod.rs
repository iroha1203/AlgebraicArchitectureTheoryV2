//! AAT 第9章 §9.4–9.5, §9.7（定理 9.12・系 9.13・命題 9.14・命題 9.15・定理 9.23）:
//! 可逆 protocol 上の holonomy 群・中心化群リフト復元・可換/非可換群切断 $H^2(H, K)$ 判定。

mod cocycle;
mod group_ops;

use crate::algebra::poly::AlgebraError;
use crate::control::check_cancelled;
use crate::ir::provenance::MathClause;
use crate::limits::ShigureLimits;
use cocycle::{invert_group_table, solve_abelian_h2_cocycle, solve_nonabelian_cocycle};
use group_ops::{
    build_product_vertical_group, compose_bijs, compute_centralizer, eval_path, find_components,
    find_conjugating_bijection, generate_perm_subgroup, generate_visible_group, invert_perm,
    is_bijection, verify_lift_commutes,
};
use std::collections::{BTreeSet, VecDeque};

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
            GroupSectionStatus::H2Obstruction { .. }
                | GroupSectionStatus::IndividualLiftFailed { .. }
        )
    }
}

#[derive(Clone, Copy)]
pub(super) struct StepRef {
    pub(super) edge_idx: usize,
    pub(super) forward: bool,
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
            vertices: comp_verts
                .iter()
                .map(|&v| spec.vertices[v].clone())
                .collect(),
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
                    let t_gpv = eval_path(spec, &edge_invs, spec.fibers[dst_root].len(), &gpv);
                    let t_gpw = eval_path(spec, &edge_invs, spec.fibers[dst_root].len(), &gpw);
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
            let pv = eval_path(
                spec,
                &edge_invs,
                spec.fibers[src_root].len(),
                &tree_paths[v],
            );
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
        let ginv = (0..h_len).find(|&gi| h_mult[g_idx][gi] == 0).unwrap_or(0);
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
                    let pv = eval_path(
                        spec,
                        &edge_invs,
                        spec.fibers[src_root].len(),
                        &tree_paths[v],
                    );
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
