import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.H1

/-!
# 例20.10　三角形の原始表と二頂点併合

## Implementation notes

孤立した一つの類の頂点を添字に取り、残りの二頂点を同一視する。
商に別の辺集合を指定すると式 (20.4) との照合を要するため、逆向きの二辺も
消える辺も構成20.8 の商表を直接使って計算する。
-/

namespace SHIGURE.Coarsening.Triangle

/-- 例20.10 の頂点を巡回する置換。 -/
def rotation : Equiv.Perm (Fin 3) where
  toFun i := i + 1
  invFun i := i + 2
  left_inv := by decide
  right_inv := by decide

/-- 例20.10 の原始表。唯一の値が全頂点を支持する。 -/
abbrev cycle : Table where
  S := Unit
  T := Unit
  V := Fin 3
  read := id
  surj := Function.surjective_id
  edge v w := rotation v = w
  edgeDec := fun _ _ => by infer_instance
  noLoop := by decide
  support _ _ := True
  supportDec := fun _ _ => isTrue trivial
  supported _ := ⟨(), trivial⟩

/-- 例20.10 の二頂点併合。添字は単独で残る頂点を表す。 -/
def merge (i : Fin 3) : cycle.Candidate :=
  (⊥, Partition.kernel fun v : Fin 3 => decide (v = i))

/-- 例20.10 の原始辺の肯定・否定例。逆向きは元の表に無い。 -/
theorem directed : cycle.edge 0 1 ∧ ¬ cycle.edge 1 0 := by
  change rotation 0 = 1 ∧ ¬ rotation 1 = 0
  decide

/-- 例20.10 の併合で 0 と 1 の像は同じで 2 の像は異なる。 -/
theorem merge_two :
    (merge 2).2.proj 0 = (merge 2).2.proj 1 ∧
    (merge 2).2.proj 1 ≠ (merge 2).2.proj 2 := by
  rw [Partition.proj_eq, Ne, Partition.proj_eq]
  change (decide ((0 : Fin 3) = 2) = decide ((1 : Fin 3) = 2)) ∧
    ¬ decide ((1 : Fin 3) = 2) = decide ((2 : Fin 3) = 2)
  decide

/-- 例20.10 の商では逆向きの二本を残し、同じ類の両端を持つ辺は消す。 -/
theorem opposite_edges :
    let q := (merge 2).2.proj
    let N := cycle.quotient (merge 2)
    N.edge (q 1) (q 2) ∧ N.edge (q 2) (q 1) ∧ ¬ N.edge (q 0) (q 1) := by
  refine ⟨⟨merge_two.2, 1, 2, rfl, rfl, rfl⟩,
    ⟨Ne.symm merge_two.2, 2, 0, rfl, rfl, merge_two.1⟩, ?_⟩
  exact fun h => h.1 merge_two.1

/-- 例20.10 の併合前の全可視グラフ。 -/
abbrev fine := cycle.graph Set.univ

/-- 例20.10 の 0 と 1 を併合した全可視グラフ。 -/
abbrev pair := (cycle.quotient (merge 2)).graph Set.univ

/-- 例20.10 の三つの有向辺を始点で指定する。 -/
def side (i : Fin 3) : fine.E :=
  ⟨⟨(i, rotation i), rfl⟩, (), ⟨trivial, trivial⟩, trivial⟩

/-- 例20.10 の三辺の列挙は全射。 -/
theorem side_surjective : Function.Surjective side := by
  intro e
  exact ⟨e.val.val.1, cycle.edge_ext Set.univ rfl e.val.property⟩

/-- 例20.10 の併合後、併合された頂点から単独の頂点へ向かう辺。 -/
def forward : pair.E :=
  ⟨⟨((merge 2).2.proj 1, (merge 2).2.proj 2), opposite_edges.1⟩,
    (merge 2).1.proj (), ⟨cycle.maps_support _ (v := 1) trivial,
      cycle.maps_support _ (v := 2) trivial⟩, trivial⟩

/-- 例20.10 の併合後に残る逆向きの辺。 -/
def backward : pair.E :=
  ⟨⟨((merge 2).2.proj 2, (merge 2).2.proj 1), opposite_edges.2.1⟩,
    (merge 2).1.proj (), ⟨cycle.maps_support _ (v := 2) trivial,
      cycle.maps_support _ (v := 1) trivial⟩, trivial⟩

/-- 例20.10 の商辺の分類。順序対が異なる二本だけが残る。 -/
theorem pair_edges (e : pair.E) : e = forward ∨ e = backward := by
  obtain ⟨hne, x, y, hxy, hx, hy⟩ := e.val.property
  change rotation x = y at hxy
  subst y
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 x with rfl | rfl | rfl
  · exact (hne (hx.symm.trans (merge_two.1.trans hy))).elim
  · exact Or.inl ((cycle.quotient (merge 2)).edge_ext Set.univ hx.symm hy.symm)
  · exact Or.inr ((cycle.quotient (merge 2)).edge_ext Set.univ hx.symm
      (hy.symm.trans merge_two.1))

/-- 例20.10 の二辺は異なる始点を持つ。 -/
theorem forward_ne_backward : forward ≠ backward := by
  intro h
  exact merge_two.2 (congrArg (fun e : pair.E => e.val.val.1) h)

/-- 例20.10 の商には併合した類と単独の頂点の類だけが残る。 -/
theorem pair_vertices (x : pair.V) : x = pair.s forward ∨ x = pair.t forward := by
  obtain ⟨i, hi⟩ := (merge 2).2.surjective x.val
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl
  · exact Or.inl (Subtype.ext (hi.symm.trans merge_two.1))
  · exact Or.inl (Subtype.ext hi.symm)
  · exact Or.inr (Subtype.ext hi.symm)

/-- 例20.10 の構成20.8 による比較で一辺は縮約され、残りの二辺は反対向きに移る。 -/
theorem side_images :
    let m := cycle.visibleMap (merge 2) Set.univ
    m.e (side 0) = none ∧ m.e (side 1) = some forward ∧ m.e (side 2) = some backward :=
  ⟨(cycle.visibleMap_none _ _ _).mpr merge_two.1,
    (cycle.visibleMap_some _ _ _ _).mpr ⟨rfl, rfl⟩,
    (cycle.visibleMap_some _ _ _ _).mpr ⟨rfl, merge_two.1⟩⟩

end SHIGURE.Coarsening.Triangle
