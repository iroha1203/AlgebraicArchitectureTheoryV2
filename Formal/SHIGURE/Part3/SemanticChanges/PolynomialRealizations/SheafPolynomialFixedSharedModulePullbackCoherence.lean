import Formal.SHIGURE.Part2.Schemes.ModulePullbackConstraints

/-! # Forward module pullback comparisons for rooted triangles -/

universe u

noncomputable section
namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {W X Y Z : Scheme.{u}}

/-- Pullback along an equal scheme arrow gives precisely the carrier equality transport. -/
theorem modulePullbackCongr_app {f g : Y ⟶ X} (same : f = g) (M : X.Modules) :
    (Scheme.Modules.pullbackCongr same).hom.app M =
      eqToHom (congrArg (fun q => (Scheme.Modules.pullback q).obj M) same) := by
  cases same
  rfl

/-- The forward module compositor followed by the identity triangle is
the native module unit at the pulled carrier. -/
theorem modulePullback_atId_hom (p : Y ⟶ X) (M : X.Modules) :
    (Scheme.Modules.pullbackComp (𝟙 Y) p).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.id_comp p)).hom.app M =
      (Scheme.Modules.pullbackId Y).hom.app ((Scheme.Modules.pullback p).obj M) := by
  have unit := congrArg (fun η => η.app M) (Scheme.Modules.pseudofunctor_right_unitality p)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at unit
  apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 Y) p).inv.app M)).1
  rw [Iso.inv_hom_id_app_assoc]
  exact unit.symm

/-- Pasting two actual triangles over the same root is native pullback associativity. -/
theorem moduleTrianglePasting (M : X.Modules) (p : Y ⟶ X)
    (f : Z ⟶ Y) (g : W ⟶ Z) (q : Z ⟶ X) (r : W ⟶ X)
    (hf : f ≫ p = q) (hg : g ≫ q = r) (hfg : (g ≫ f) ≫ p = r) :
    (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp f p).hom.app M ≫
        (Scheme.Modules.pullbackCongr hf).hom.app M) ≫
        (Scheme.Modules.pullbackComp g q).hom.app M ≫
        (Scheme.Modules.pullbackCongr hg).hom.app M =
      (Scheme.Modules.pullbackComp g f).hom.app ((Scheme.Modules.pullback p).obj M) ≫
        (Scheme.Modules.pullbackComp (g ≫ f) p).hom.app M ≫
        (Scheme.Modules.pullbackCongr hfg).hom.app M := by
  cases hf
  cases hg
  simp only [modulePullbackCongr_app rfl, eqToHom_refl, Category.comp_id]
  exact modulePullback_assoc_hom g f p M

end SHIGURE.PolynomialRealizations.FixedShared
