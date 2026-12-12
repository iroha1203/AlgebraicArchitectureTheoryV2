import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalFixedFrameComposition
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPullbackCoherence

/-! # Actual composition comparisons for models, maps and retained lines in Theorem 8.6

## Implementation notes

Use the model composition isomorphism from Proposition 7.9 and the
specified equality of base maps. An equality of carrier ranks would
give no comparison of the two actual pullbacks or the retained maps.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies

variable {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) {q : Z ⟶ X} (h : g ≫ f = q)

/-- The model comparison has the actual canonical module composition
component. -/
theorem testCompositionIso_hom_onSort {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
    (M : SheafPolynomialModel X T n d) (s : T.signature.SortType) :
    (M.pullbackCompIso f g).hom.onSort s =
      (moduleCompositionIso f g (g ≫ f) rfl (M.str.carrier s)).hom := by
  rw [SheafPolynomialModel.pullbackCompIso_hom_onSort]
  change (Scheme.Modules.pullbackComp g f).hom.app (M.str.carrier s) =
    (Scheme.Modules.pullbackComp g f).hom.app (M.str.carrier s) ≫ 𝟙 _
  exact (Category.comp_id _).symm

/-- The independently provided rectangular H commutes with the same two
actual canonical module comparisons. -/
theorem testComposition_naturality {M N : X.Modules} (H : M ⟶ N) :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map H) ≫
        (moduleCompositionIso f g q h N).hom =
      (moduleCompositionIso f g q h M).hom ≫ (Scheme.Modules.pullback q).map H :=
  (Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr h).hom.naturality H

/-- Two consecutive pullbacks of a retained parameter column give the
original pullback of the parameter through the same target composition.
The source line comparison is canonical. -/
theorem testComposition_parameter {M : X.Modules} (H : Marked.freeModuleSheaf X 1 ⟶ M) :
    (freeModuleSheafPullbackIso g 1).inv ≫
      (Scheme.Modules.pullback g).map ((freeModuleSheafPullbackIso f 1).inv ≫
        (Scheme.Modules.pullback f).map H) ≫ (moduleCompositionIso f g q h M).hom =
      (freeModuleSheafPullbackIso q 1).inv ≫ (Scheme.Modules.pullback q).map H := by
  cases h
  have square :
      (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map H) ≫
        (Scheme.Modules.pullbackComp g f).hom.app M =
      (Scheme.Modules.pullbackComp g f).hom.app (Marked.freeModuleSheaf X 1) ≫
        (Scheme.Modules.pullback (g ≫ f)).map H :=
    (Scheme.Modules.pullbackComp g f).hom.naturality H
  change (freeModuleSheafPullbackIso g 1).inv ≫
      (Scheme.Modules.pullback g).map ((freeModuleSheafPullbackIso f 1).inv ≫
        (Scheme.Modules.pullback f).map H) ≫ ((Scheme.Modules.pullbackComp g f).hom.app M ≫ 𝟙 _) =
      (freeModuleSheafPullbackIso (g ≫ f) 1).inv ≫ (Scheme.Modules.pullback (g ≫ f)).map H
  simp only [Category.comp_id, CategoryTheory.Functor.map_comp, Category.assoc, square]
  simpa only [Category.assoc] using congrArg (fun p => p ≫ (Scheme.Modules.pullback (g ≫ f)).map H)
    (freeModuleSheafPullbackIso_inv_comp f g 1)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
