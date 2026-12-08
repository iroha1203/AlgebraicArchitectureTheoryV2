import Formal.SHIGURE.Part2.Families.StructuredOperationDescent

/-! # Coherence of actual module composition along prescribed chart maps -/

universe u
noncomputable section

namespace SHIGURE.RealizationFamilies

open AlgebraicGeometry CategoryTheory

/-- An actual isomorphism of original modules commutes with the composition
comparison, at both endpoints of the same test. -/
theorem moduleCompositionIso_mapIso {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) {q : Z ⟶ X} (hq : g ≫ f = q)
    {M N : X.Modules} (c : M ≅ N) :
    (Scheme.Modules.pullback g).mapIso ((Scheme.Modules.pullback f).mapIso c) ≪≫
        moduleCompositionIso f g q hq N =
      moduleCompositionIso f g q hq M ≪≫ (Scheme.Modules.pullback q).mapIso c := by
  apply Iso.ext
  exact ((Scheme.Modules.pullbackComp g f ≪≫ Scheme.Modules.pullbackCongr hq).hom.naturality c.hom)

end SHIGURE.RealizationFamilies
