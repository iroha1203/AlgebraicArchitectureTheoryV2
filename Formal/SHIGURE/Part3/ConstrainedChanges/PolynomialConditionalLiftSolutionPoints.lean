import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalSolutionRecords

/-! # Lifting the actual map on scheme points

## Implementation notes

Use full faithfulness of the projection to endpoint records.
The source and target can have different allowed subsets.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine

open CategoryTheory

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (R : B ⥤ C) (h : R.FullyFaithful) (F : A ⥤ C) (p : A → B)
    (e : ∀ x, R.obj (p x) ≅ F.obj x)

/-- Corollary 8.9. Give the prescribed images of the points their
coefficient action on arrows using all endpoint comparisons. -/
def liftSolutionPoints : A ⥤ B :=
  let F' := F.copyObj (fun x => R.obj (p x)) (fun x => (e x).symm)
  letI := h.faithful
  Functor.Faithful.div F' R p (fun _ => rfl)
    (fun f => h.preimage (F'.map f)) (heq_of_eq (h.map_preimage _))

/-- The projection is natural on every arrow of the coefficient
action, with the original comparison at each point. -/
def liftSolutionPointsIso : liftSolutionPoints R h F p e ⋙ R ≅ F := by
  refine NatIso.ofComponents e ?_
  intro x y m
  change R.map (h.preimage ((e x).hom ≫ F.map m ≫ (e y).inv)) ≫
    (e y).hom = (e x).hom ≫ F.map m
  simp

/-- The lifted action reads the prescribed object and the
comparison uses exactly the specified isomorphism. -/
theorem liftSolutionPoints_read (x : A) :
    (liftSolutionPoints R h F p e).obj x = p x ∧
      (liftSolutionPointsIso R h F p e).app x = e x :=
  ⟨rfl, rfl⟩

end SHIGURE.ConstrainedChanges.FinitePolynomialConditionalAffine
