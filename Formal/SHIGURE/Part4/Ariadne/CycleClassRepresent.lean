import Formal.SHIGURE.Part4.Ariadne.CycleClassMoves

/-! # Representatives in nonempty scopes of Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate)

/-- Place the full displacement on the return edge, with zero outward shift. -/
def onReturn (h : right ∈ S) (w : A) : Repairs T S :=
  (pairs T S).symm ⟨(0,w),fun _ => rfl,fun hn => (hn h).elim⟩

/-- Reading the representative gives the prescribed displacement. -/
theorem return_value (h : right ∈ S) (w : A) :
    result T S (onReturn T S h w) = w := by
  rw [result, onReturn, Equiv.apply_symm_apply]
  exact (congrArg (w + ·) (map_zero T)).trans (add_zero _)

/-- In particular, under full permission each repair has a comparison
to one whose outward operation has no shift. -/
theorem normalize (a : Repairs T Set.univ) :
    ∃ b : Repairs T Set.univ, (pairs T Set.univ b).val.1 = 0 ∧
      result T Set.univ b = result T Set.univ a ∧ Nonempty (a ⟶ b) := by
  refine ⟨onReturn T Set.univ trivial (result T Set.univ a), ?_, return_value _ _ _ _, ?_⟩
  · rw [onReturn, Equiv.apply_symm_apply]
  · rw [same_class, invariant, invariant, return_value]

/-- The inverse linear operation also realizes any displacement
when only the outward edge is allowed. -/
def onOutward (h : left ∈ S) (w : A) : Repairs T S :=
  (pairs T S).symm ⟨(T.symm w,0),fun hn => (hn h).elim,fun _ => rfl⟩

/-- At least one permission suffices for every displacement. -/
theorem result_onto (h : S.Nonempty) : Function.Surjective (result T S) := by
  intro w
  obtain ⟨d,hd⟩ := h
  rcases candidates d with rfl | rfl
  · refine ⟨onOutward T S hd w, ?_⟩
    rw [result, onOutward, Equiv.apply_symm_apply]
    exact (zero_add _).trans (T.apply_symm_apply w)
  · exact ⟨_, return_value T S hd w⟩

end SHIGURE.Ariadne.RoundTrip
