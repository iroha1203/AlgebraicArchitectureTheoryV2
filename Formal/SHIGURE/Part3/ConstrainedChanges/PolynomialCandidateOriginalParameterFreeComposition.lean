import Formal.SHIGURE.Part2.Families.StructuredOperationDescent
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence

/-! # Composition of canonical free sheaf frames -/

universe u v
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise

open AlgebraicGeometry CategoryTheory SchemeDescent
open RealizationFamilies

/-- Successive standard free frames agree with the actual module comparison
for the specified equality of base maps. -/
theorem freeSourceComposition {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (q : Z ⟶ X) (eq : g ≫ f = q) (m : ℕ) :
    (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f m).hom ≫
        (freeModuleSheafPullbackIso g m).hom =
      (moduleCompositionIso f g q eq (Marked.freeModuleSheaf X m)).hom ≫
        (freeModuleSheafPullbackIso q m).hom := by
  subst q
  let M := Marked.freeModuleSheaf X m
  let c := (Scheme.Modules.pullbackComp g f).hom.app M
  let a := freeModuleSheafPullbackIso (g ≫ f) m
  let d := (moduleCompositionIso f g (g ≫ f) rfl M).hom
  have comparison : d = c := by
    change c ≫ 𝟙 _ = c
    exact Category.comp_id c
  have standard : (Scheme.Modules.pullback g).map (freeModuleSheafPullbackIso f m).hom ≫
      (freeModuleSheafPullbackIso g m).hom = c ≫ a.hom :=
    freeModuleSheafPullbackIso_comp f g m
  exact standard.trans (congrArg (fun h => h ≫ a.hom) comparison.symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise
