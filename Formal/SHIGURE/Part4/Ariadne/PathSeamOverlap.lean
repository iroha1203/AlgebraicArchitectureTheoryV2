import Formal.SHIGURE.Part4.Ariadne.PathSeamData

/-! # The actual overlap groupoid in Example 11.15 -/

noncomputable section
namespace SHIGURE.Ariadne.TwoStep
open AffineTower Quiver

open CategoryTheory

/-- The intersection keeps the middle vertex and no edge. -/
abbrev overlap := (part false).inter (part true)

/-- Its unique vertex with both membership proofs. -/
def joint : overlap.vertices := ⟨.w, Or.inr rfl, Or.inl rfl⟩

/-- All shared labels are indexed by the same vertex. -/
theorem joint_only (x : overlap.vertices) : x = joint := by
  apply Subtype.ext
  exact (Set.ext_iff.mp overlap_vertices x.val).mp x.property

/-- Actual repairs on the overlap. There is no candidate in the intersection. -/
abbrev Shared := LocalRepair diagram ends overlap

/-- No correction is possible on the edgeless overlap. -/
theorem overlap_zero (a : Shared) : a.solve.h = 0 := by
  apply Subtype.ext
  funext e
  exact ((Set.ext_iff.mp overlap_edges e.val).mp e.property).elim

/-- Precisely one object of the overlap groupoid. -/
def sharedUnique : Unique Shared where
  default := (reference overlap).realize
  uniq a := (localRepairEquiv diagram ends overlap).injective
    (LocalSolution.ext ((overlap_zero a).trans (overlap_zero _).symm))

/-- Every element of the translation group acts at the shared vertex. -/
def freeArrow (a b : Shared) (t : F) : a ⟶ b where
  app _ := translate F t
  fixed x h := by
    rw [joint_only x] at h
    exact (show Vertex.w ∉ ({Vertex.p, Vertex.q} : Set Vertex) by simp) h |>.elim
  square e := by
    exact ((Set.ext_iff.mp overlap_edges e.val).mp e.property).elim

/-- The value at the shared vertex parametrizes all comparisons bijectively. -/
def seamHom (a b : Shared) : (a ⟶ b) ≃ F where
  toFun f := vector (f.app joint)
  invFun := freeArrow a b
  left_inv f := by
    apply LocalReident.ext
    intro x
    rw [joint_only x]
    exact translate_vector _
  right_inv t := vector_translate t

end SHIGURE.Ariadne.TwoStep
