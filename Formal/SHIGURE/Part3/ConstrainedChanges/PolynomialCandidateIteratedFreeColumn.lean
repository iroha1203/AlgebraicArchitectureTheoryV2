import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentNativePullback

/-! # Successive pullbacks of marked columns

## Implementation notes

The free source of each column has the prescribed comparison of
Proposition 7.9. Use its inverse before the actual pulled map.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidateComparisonFrames
open PolynomialCandidatePointPairwise.RawPairwiseGL RealizationFamilies.Quotient

variable {X Y Z : Scheme.{u}} {n : ℕ} {M : X.Modules}

/-- The identity comparison of Theorem 8.6 takes the pulled
column back to the given column, in every finite arity. -/
theorem pullFreeColumn_unit (p : Marked.freeModuleSheaf X n ⟶ M) :
    pullFreeColumn (𝟙 X) p ≫ (Scheme.Modules.pullbackId X).hom.app M = p := by
  have e : (Scheme.Modules.pullbackId X).hom.app (Marked.freeModuleSheaf X n) =
      (freeModuleSheafPullbackIso (𝟙 X) n).hom := (freeModuleSheafPullbackIso_id X n).symm
  unfold pullFreeColumn
  rw [Category.assoc, (Scheme.Modules.pullbackId X).hom.naturality p, e, Iso.inv_hom_id_assoc]
  rfl

/-- The compositor of Theorem 8.6 identifies successive and direct
restriction of every labelled column of Definition 8.5. -/
theorem pullFreeColumn_pair (f : Y ⟶ X) (g : Z ⟶ Y) (p : Marked.freeModuleSheaf X n ⟶ M) :
    pullFreeColumn g (pullFreeColumn f p) ≫ (Scheme.Modules.pullbackComp g f).hom.app M =
      pullFreeColumn (g ≫ f) p := by
  have nat := (Scheme.Modules.pullbackComp g f).hom.naturality p
  simp only [Functor.comp_map] at nat
  unfold pullFreeColumn
  rw [Functor.map_comp, Category.assoc, Category.assoc, nat]
  simpa only [Category.assoc] using congrArg
    (fun m => m ≫ (Scheme.Modules.pullback (g ≫ f)).map p)
    (freeModuleSheafPullbackIso_inv_comp f g n)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
