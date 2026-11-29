import Formal.SHIGURE.Part2.Schemes.StackAtlasModuleAmbientMaps

/-! # Chart-image epimorphisms of actual atlas-generated residual families -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u
/-- An actual unit constraint turns an identity-pullback comparison square
into an ordinary comparison of the original source maps. -/
private theorem inverse_unit_square {C : Type*} [Category C]
    (H : C ⥤ C) (unit : H ≅ 𝟭 C) {M N K : C}
    (a : M ⟶ K) (b : N ⟶ K) (c : H.obj M ⟶ N)
    (h : H.map a ≫ unit.hom.app K = c ≫ b) :
    (unit.inv.app M ≫ c) ≫ b = a := by
  rw [Category.assoc, ← h, ← Category.assoc, ← unit.inv.naturality a]
  simp only [Functor.id_map, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- An identity-normalized actual comparison preserves the original
source module while changing the genuine lifting cover. -/
def generatedChartLiftComparisonIso {F : StackGeometry.SchemePF.{u}}
    {X : Scheme.{u}} {x : F.obj (.mk (op X))}
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    (A : StackAtlasModuleAction F x) {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T) : (s.descendedModule A).obj ≅ (t.descendedModule A).obj := by
  letI := hF T.base
  exact ((Scheme.Modules.pullbackId T.base).app (s.descendedModule A).obj).symm ≪≫
    (quasiCoherentModulesProperty.prop (.mk (op T.base))).ι.mapIso
      (s.comparisonAlong t A (𝟙 T))

/-- Changing a genuine lifting cover preserves the actual generated map
into an original Cartesian coherent ambient module. -/
theorem generatedChartLiftComparisonIso_ambient {F : StackGeometry.SchemePF.{u}}
    {X : Scheme.{u}} {x : F.obj (.mk (op X))} (E : ModuleOnStackData F)
    (hQC : E.IsQuasiCoherent) (hCart : E.IsCartesian) (hCoh : E.IsCoherent)
    (hF : ∀ Y : Scheme.{u}, IsGroupoid (F.obj (.mk (op Y))))
    {A : StackAtlasModuleAction F x} {T : CoGrothendieck F}
    (s t : StackAtlasLocalLifts F x T)
    (m : StackAtlasModuleAction.Hom A (StackAtlasModuleAction.ofModuleOnStackData E hQC hCart hCoh hF x)) :
    (generatedChartLiftComparisonIso hF A s t).hom ≫ t.ambientMap E hQC hCart hCoh hF m =
      s.ambientMap E hQC hCart hCoh hF m := by
  letI := hF T.base
  have h := s.ambientMap_comparisonAlong E hQC hCart hCoh hF t (𝟙 T) m
  rw [hCoh.1 T] at h
  change ((Scheme.Modules.pullbackId T.base).inv.app (s.descendedModule A).obj ≫
      (s.comparisonAlong t A (𝟙 T)).hom.hom) ≫ t.ambientMap E hQC hCart hCoh hF m = _
  exact inverse_unit_square (Scheme.Modules.pullback (𝟙 T.base)) (Scheme.Modules.pullbackId T.base)
    (s.ambientMap E hQC hCart hCoh hF m) (t.ambientMap E hQC hCart hCoh hF m)
    (s.comparisonAlong t A (𝟙 T)).hom.hom h

end SHIGURE.StackQuantities.ResidualPieceSources
