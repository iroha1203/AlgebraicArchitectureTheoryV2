import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # Recovering automorphisms of evaluated solutions

## Implementation notes

Use the projection back to the fixed record to detect the
comparison. The equivalence on the evaluated fibers reflects
identity arrows in both directions.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open CategoryTheory

/-- Corollary 8.9. A loop on an allowed record determines a
nonidentity candidate comparison whenever its original arrow
is nonidentity. The comparison in (8.1) lies over that same arrow. -/
theorem recoverEvaluatedLoop {C D Z : Type*} [Groupoid C] [Groupoid D]
    (E : C ⥤ Discrete Z) (V : Set Z) (e : D ≌ EvaluatedFiber E V)
    (x : C) (m : x ⟶ x) (ne : m ≠ 𝟙 x) (allowed : (E.obj x).as ∈ V) :
    ∃ (y : EvaluatedFiber E V) (f : y ⟶ y) (h : y.fst = x),
      eqToHom h.symm ≫ f.fst ≫ eqToHom h = m ∧ e.inverse.map f ≠ 𝟙 _ := by
  let y : EvaluatedFiber E V := ⟨x, ⟨⟨(E.obj x).as, allowed⟩⟩, Iso.refl _⟩
  let f := evaluatedHomEquiv E V y y m
  refine ⟨y, f, rfl, ?_, ?_⟩
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rfl
  · intro eq
    have he := e.inverse.map_injective (eq.trans (e.inverse.map_id y).symm)
    exact ne (congrArg (fun t : y ⟶ y => t.fst) he)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
