import Formal.SHIGURE.Part5.Numbering.NumberPoint
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sets.Closeds

/-!
# 命題D.9・定理16.32　番号付け被覆の連結成分

## Implementation notes

連結基底の一点上の有限ファイバーに制限すると、異なる開閉部分を区別できる。
従って各点を含む開閉部分の交叉は有限交叉であり、それが連結成分になる。
基底の局所連結性や準コンパクト性を仮定せず、番号付け被覆以外の有限 étale 射にも
同じ議論を使えるよう、成分は mathlib の `connectedComponent` のまま扱う。
-/

open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
namespace SHIGURE.Diagnostic.Numbering

/-- 命題D.9 の成分の開閉性を支える位相補題。開閉部分の有限性は
`finite_clopens` で有限 étale 射と基底の連結性から得る。 -/
private theorem isClopen_component_of_finite {X : Type*} [TopologicalSpace X]
    [Finite (Clopens X)] (x : X) : IsClopen (connectedComponent x) := by
  let C := ⋂ S : {S : Clopens X // x ∈ S}, (S.val : Set X)
  have hC : IsClopen C := isClopen_iInter_of_finite fun S => S.val.isClopen
  have hx : x ∈ C := Set.mem_iInter.mpr fun S => S.property
  have hmin {T : Set X} (hT : IsClopen T) (ht : x ∈ T) : C ⊆ T :=
    Set.iInter_subset (fun S : {S : Clopens X // x ∈ S} => (S.val : Set X)) ⟨⟨T, hT⟩, ht⟩
  have heq {V : Set C} (hV : IsClopen V) (hv : (⟨x, hx⟩ : C) ∈ V) : V = Set.univ := by
    have hi : IsClopen (Subtype.val '' V : Set X) :=
      ⟨hC.isClosed.isClosedMap_subtype_val _ hV.isClosed,
        hC.isOpen.isOpenMap_subtype_val _ hV.isOpen⟩
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨z, hz, e⟩ := hmin hi ⟨⟨x, hx⟩, hv, rfl⟩ y.property
    exact (Subtype.ext e : z = y) ▸ hz
  have hconn : IsPreconnected C := by
    rw [isPreconnected_iff_preconnectedSpace, preconnectedSpace_iff_clopen]
    intro V hV
    by_cases hv : (⟨x, hx⟩ : C) ∈ V
    · exact Or.inr (heq hV hv)
    · left
      rw [← compl_compl V, heq hV.compl hv, Set.compl_univ]
  rw [Set.Subset.antisymm (hC.connectedComponent_subset hx) (hconn.subset_connectedComponent hx)]
  exact hC

variable {U W : Scheme.{u}} [ConnectedSpace U] (q : W ⟶ U) [IsFinite q] [Etale q]

/-- 命題D.9 の非空な開閉部分による被覆。本文の有限性で閉写像、étale 性で
開写像を得て、連結基底で像を決定する。 -/
theorem image_nonempty_clopen {S : Set W} (hS : IsClopen S) (hne : S.Nonempty) :
    q '' S = Set.univ :=
  IsClopen.eq_univ ⟨q.isClosedMap _ hS.isClosed, q.isOpenMap _ hS.isOpen⟩ (hne.image q)

include q

/-- 命題D.9 の開閉部分の有限性。本文の連結基底上の有限 étale 射について、
開閉部分が一つのファイバーへの制限で決まることを使う。 -/
theorem finite_clopens : Finite (Clopens W) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  let F := q ⁻¹' {u}
  haveI : Finite F := (q.finite_preimage_singleton u).to_subtype
  let r : Clopens W → Set F := fun S => Subtype.val ⁻¹' (S : Set W)
  have hsub {S T : Clopens W} (h : r S ⊆ r T) : S ≤ T := by
    intro w hw
    by_contra ht
    have he := image_nonempty_clopen q (S.isClopen.diff T.isClopen) ⟨w, hw, ht⟩
    obtain ⟨v, hv, e⟩ := Set.eq_univ_iff_forall.mp he u
    exact hv.2 (h (a := ⟨v, e⟩) hv.1)
  exact Finite.of_injective r fun _ _ e => le_antisymm (hsub e.subset) (hsub e.symm.subset)

/-- 命題D.9 で選択する番号付けの連結成分。本文の連結基底上の有限 étale 射
から得た `finite_clopens` を使い、任意の成分が開閉であることを示す。 -/
theorem isClopen_connectedComponent (w : W) : IsClopen (connectedComponent w) :=
  letI := finite_clopens q
  isClopen_component_of_finite w

/-- 命題D.9 の各成分による基底の被覆。有限 étale 射の成分は開閉で、
その像は基底の連結性により全体となる。 -/
theorem image_connectedComponent (w : W) : q '' connectedComponent w = Set.univ :=
  image_nonempty_clopen q (isClopen_connectedComponent q w) connectedComponent_nonempty

/-- 命題D.9 の連結成分の有限性。本文の連結基底上で、有限 étale 射の
一点上の有限ファイバーから成分集合への全射を得る。 -/
theorem finite_connectedComponents : Finite (ConnectedComponents W) := by
  obtain ⟨u⟩ := (inferInstance : Nonempty U)
  haveI := (q.finite_preimage_singleton u).to_subtype
  refine Finite.of_surjective
    (fun v : ↥(q ⁻¹' {u}) => ConnectedComponents.mk v.val) ?_
  intro c
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨v, hv, e⟩ := Set.eq_univ_iff_forall.mp (image_connectedComponent q w) u
  exact ⟨⟨v, e⟩, ConnectedComponents.coe_eq_coe'.mpr hv⟩

end SHIGURE.Diagnostic.Numbering
