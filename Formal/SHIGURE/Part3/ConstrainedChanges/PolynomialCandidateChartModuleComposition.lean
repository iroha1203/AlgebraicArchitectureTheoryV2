import Formal.SHIGURE.Part2.Families.StructuredOperationDescent

/-! # Coherence of actual module composition along prescribed chart maps -/

universe u
noncomputable section

namespace SHIGURE.RealizationFamilies

open AlgebraicGeometry CategoryTheory

private theorem cancelIso {C : Type*} [Category C] {A B Z : C}
    (i : A ≅ B) (x : B ⟶ Z) (y : A ⟶ Z) (h : i.hom ≫ x = y) : x = i.inv ≫ y := by
  rw [← h]
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

/-- Composition isomorphisms of actual pulled modules agree in the two
orders, using the given maps to the test and the same base map. -/
theorem moduleCompositionIso_assoc {X U Y Z : Scheme.{u}}
    (f : U ⟶ X) (g : Y ⟶ U) (h : Z ⟶ Y)
    {g' : Z ⟶ U} {q : Y ⟶ X} {q' : Z ⟶ X}
    (hg : h ≫ g = g') (hq : g ≫ f = q)
    (ht : h ≫ q = q') (ht' : g' ≫ f = q') (M : X.Modules) :
    (Scheme.Modules.pullback h).mapIso (moduleCompositionIso f g q hq M) ≪≫
      moduleCompositionIso q h q' ht M =
    moduleCompositionIso g h g' hg ((Scheme.Modules.pullback f).obj M) ≪≫
      moduleCompositionIso f g' q' ht' M := by
  cases hg
  cases hq
  cases ht
  have hc := congrArg (fun a => a.app M) (Scheme.Modules.pseudofunctor_associativity h g f)
  change (Scheme.Modules.pullbackComp h (g ≫ f)).inv.app M ≫
    (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).inv.app M) ≫
    (Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj M) ≫
    (Scheme.Modules.pullbackComp (h ≫ g) f).hom.app M =
    (Scheme.Modules.pullbackCongr (Category.assoc h g f)).inv.app M at hc
  have ha := cancelIso
    ((Scheme.Modules.pullback h).mapIso ((Scheme.Modules.pullbackComp g f).app M)).symm _ _
    (cancelIso ((Scheme.Modules.pullbackComp h (g ≫ f)).app M).symm _ _ hc)
  have hh := congrArg (· ≫ (Scheme.Modules.pullbackCongr (Category.assoc h g f)).hom.app M) ha
  apply Iso.ext
  change (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app M ≫ 𝟙 _) ≫
    ((Scheme.Modules.pullbackComp h (g ≫ f)).hom.app M ≫ 𝟙 _) =
    ((Scheme.Modules.pullbackComp h g).hom.app ((Scheme.Modules.pullback f).obj M) ≫ 𝟙 _) ≫
      ((Scheme.Modules.pullbackComp (h ≫ g) f).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc h g f)).hom.app M)
  simpa only [Category.comp_id, Category.assoc, Iso.inv_hom_id_app] using hh.symm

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
