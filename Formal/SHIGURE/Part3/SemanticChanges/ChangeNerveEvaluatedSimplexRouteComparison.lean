import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedSimplexComparison

/-! # Ordinal naturality of an original pasted two-step comparison

## Implementation notes

The endpoint comparisons come from `changeNerveMapComp`. Their identity
components are simplified before specializing the law to a concrete model
category, so the reflection proof uses only the common path evaluation.
-/

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory EvaluatedTransport

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  {X Y : ℕ → Type*} [∀ n, Category* (X n)] [∀ n, Category* (Y n)]
  (E : ∀ n, X n ≌ ChangeNerveGroupoid A n) (E' : ∀ n, Y n ≌ ChangeNerveGroupoid C n)
  (F : A ⥤ B) (G : B ⥤ C) (F' : A ⥤ B') (G' : B' ⥤ C)
  (L R : ∀ n, X n ⥤ Y n)
  (left : ∀ n, L n ⋙ (E' n).functor ≅ (E n).functor ⋙ (changeNerveMap F n ⋙ changeNerveMap G n))
  (right : ∀ n, R n ⋙ (E' n).functor ≅ (E n).functor ⋙ (changeNerveMap F' n ⋙ changeNerveMap G' n))

/-- The two ordinal pastings for a comparison of complete two-step routes. -/
def EvaluatedTransportRouteComparisonSimplexLaw (lifted : ∀ n, L n ≅ R n)
    {m n : SimplexCategory} (θ : m ⟶ n) : Prop :=
  EvaluatedTransportComparisonSimplexLaw E E' (F := F ⋙ G) (G := F' ⋙ G') L R left right lifted θ

/-- Insert the nerve compositors at both ends of a given composite isomorphism to test its ordinal
naturality in Theorem 7.7. -/
private def routeComparison (χ : F ⋙ G ≅ F' ⋙ G') (n : ℕ) :=
  (changeNerveMapComp F G n).symm ≪≫ changeNerveMapIso χ n ≪≫ changeNerveMapComp F' G' n

/-- The native comparison with both endpoint route identifications satisfies the
same ordinal naturality after lifting, on complete actual raw paths. -/
theorem evaluatedTransportRouteComparison_simplex (χ : F ⋙ G ≅ F' ⋙ G')
    {m n : SimplexCategory} (θ : m ⟶ n) :
    EvaluatedTransportRouteComparisonSimplexLaw E E' F G F' G' L R left right
      (fun r => lift (Functor.FullyFaithful.ofFullyFaithful (E' r).functor)
        (left r) (right r) (routeComparison F G F' G' χ r)) θ := by
  have route_eq : ∀ r, routeComparison F G F' G' χ r = changeNerveMapIso χ r := by
    intro r
    simp only [routeComparison, changeNerveMapComp, Iso.refl_symm, Iso.trans_refl]
    exact Iso.refl_trans (changeNerveMapIso χ r)
  have lifted_eq :
      (fun r => lift (Functor.FullyFaithful.ofFullyFaithful (E' r).functor)
        (left r) (right r) (routeComparison F G F' G' χ r)) =
      evaluatedTransportComparison E E' χ L R left right := by
    funext r
    exact congrArg (fun e => lift (Functor.FullyFaithful.ofFullyFaithful (E' r).functor)
      (left r) (right r) e) (route_eq r)
  rw [lifted_eq]
  exact evaluatedTransportComparison_simplex E E' χ L R left right θ

end SHIGURE.SemanticChanges
