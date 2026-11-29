import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! # Component formulas for module pullback constraints

These are the ordinary scheme-module pullback constraints, with the actual
transport along equality of scheme morphisms retained at each component.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory

universe u

/-- Mapping the identity pullback comparison is the composition comparison
followed by the original transport along the scheme's right-unit law. -/
theorem modulePullback_mapId_hom {Y T : Scheme.{u}} (q : Y ⟶ T) (M : T.Modules) :
    (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackId T).hom.app M) =
      (Scheme.Modules.pullbackComp q (𝟙 T)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.comp_id q)).hom.app M := by
  have h := congrArg (fun η => η.app M) (Scheme.Modules.pseudofunctor_left_unitality q)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app] at h
  change (Scheme.Modules.pullbackComp q (𝟙 T)).inv.app M ≫
      (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackId T).hom.app M) =
        (Scheme.Modules.pullbackCongr (Category.comp_id q)).hom.app M at h
  apply (cancel_epi ((Scheme.Modules.pullbackComp q (𝟙 T)).inv.app M)).1
  rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  exact h

/-- The forward threefold composition square keeps the actual associativity
transport, rather than identifying equal composites by an unrelated iso. -/
theorem modulePullback_assoc_hom {W V U T : Scheme.{u}}
    (q : W ⟶ V) (f : V ⟶ U) (g : U ⟶ T) (M : T.Modules) :
    (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackComp f g).hom.app M) ≫
        (Scheme.Modules.pullbackComp q (f ≫ g)).hom.app M =
      (Scheme.Modules.pullbackComp q f).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp (q ≫ f) g).hom.app M ≫
          (Scheme.Modules.pullbackCongr (Category.assoc q f g)).hom.app M := by
  let A := (Scheme.Modules.pullback q).mapIso ((Scheme.Modules.pullbackComp f g).app M) ≪≫
    (Scheme.Modules.pullbackComp q (f ≫ g)).app M
  let B := (Scheme.Modules.pullbackComp q f).app ((Scheme.Modules.pullback g).obj M) ≪≫
    (Scheme.Modules.pullbackComp (q ≫ f) g).app M
  let E := (Scheme.Modules.pullbackCongr (Category.assoc q f g)).app M
  have h := congrArg (fun η => η.app M) (Scheme.Modules.pseudofunctor_associativity q f g)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at h
  have normalized : A.inv ≫ B.hom = E.inv := by
    change ((Scheme.Modules.pullbackComp q (f ≫ g)).inv.app M ≫
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackComp f g).inv.app M)) ≫
      ((Scheme.Modules.pullbackComp q f).hom.app ((Scheme.Modules.pullback g).obj M) ≫
        (Scheme.Modules.pullbackComp (q ≫ f) g).hom.app M) =
      (Scheme.Modules.pullbackCongr (Category.assoc q f g)).inv.app M
    simpa only [Category.assoc] using h
  change A.hom = B.hom ≫ E.hom
  apply (cancel_epi A.inv).1
  calc
    A.inv ≫ A.hom = 𝟙 _ := A.inv_hom_id
    _ = E.inv ≫ E.hom := E.inv_hom_id.symm
    _ = (A.inv ≫ B.hom) ≫ E.hom := congrArg (fun m => m ≫ E.hom) normalized.symm
    _ = A.inv ≫ (B.hom ≫ E.hom) := Category.assoc _ _ _

end SHIGURE.SchemeDescent
