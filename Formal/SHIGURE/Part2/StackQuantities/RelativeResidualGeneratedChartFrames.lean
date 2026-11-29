import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualGeneratedChartImages
import Formal.SHIGURE.Part2.Schemes.StackModuleAtlasAction

/-! # Original source and ambient frames on refined test covers -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPieceSources
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open StackModuleAtlasActionConstruction
universe u
/-- An original common piece receives the genuine structural arrow from
any test with an identified composite atlas map. -/
def originalChartPieceArrow {F : StackGeometry.SchemePF.{u}} {X U Y : Scheme.{u}}
    (x : F.obj (.mk (op X))) (f : U ⟶ X) (h : Y ⟶ U) (r : Y ⟶ X)
    (fac : h ≫ f = r) :
    CoGrothendieck.domainCartesianLift x r ⟶ CoGrothendieck.domainCartesianLift x f :=
  ⟨h,(F.mapComp' f.op.toLoc h.op.toLoc r.op.toLoc
    (congrArg (fun a => a.op.toLoc) fac)).hom.toNatTrans.app x⟩

/-- The original piece arrow retains its actual composite to the atlas. -/
theorem originalChartPieceArrow_atlas {F : StackGeometry.SchemePF.{u}}
    {X U Y : Scheme.{u}} (x : F.obj (.mk (op X))) (f : U ⟶ X)
    (h : Y ⟶ U) (r : Y ⟶ X) (fac : h ≫ f = r) :
    originalChartPieceArrow x f h r fac ≫ CoGrothendieck.cartesianLift x f =
      CoGrothendieck.cartesianLift x r := by
  have hs := restrictionArrow_lift F x f h r fac
  dsimp only [restrictionArrow] at hs
  rw [vertical_cartesianLift] at hs
  exact hs

/-- Equality of genuine structural arrows transports their actual native
module transitions along their original base equality. -/
private theorem original_transition_congr {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) {S T : CoGrothendieck F} {f g : S ⟶ T} (equal : f = g) :
    (Scheme.Modules.pullbackCongr (congrArg CoGrothendieck.Hom.base equal)).hom.app
        (E.module T) ≫ E.transition g = E.transition f := by
  cases equal
  exact Category.id_comp _

/-- Opposite native pullback congruences cancel at an ordinary module. -/
private theorem original_pullbackCongr_cancel {X Y : Scheme.{u}} {a b : Y ⟶ X}
    (equal : a = b) (M : X.Modules) :
    (Scheme.Modules.pullbackCongr equal.symm).hom.app M ≫
      (Scheme.Modules.pullbackCongr equal).hom.app M = 𝟙 _ := by
  cases equal
  exact Category.id_comp _

/-- Original coherence computes a specified composite transition while
retaining the actual equality of the two underlying scheme morphisms. -/
theorem original_transition_composite {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCoh : E.IsCoherent)
    {S U T : CoGrothendieck F} (g : S ⟶ U) (f : U ⟶ T) (r : S ⟶ T)
    (equal : g ≫ f = r) :
    (Scheme.Modules.pullbackCongr (congrArg CoGrothendieck.Hom.base equal).symm).hom.app
        (E.module T) ≫ (Scheme.Modules.pullbackComp g.base f.base).inv.app (E.module T) ≫
      (Scheme.Modules.pullback g.base).map (E.transition f) ≫ E.transition g = E.transition r := by
  have he := original_transition_congr E equal
  rw [hCoh.2 g f] at he
  have hc := original_pullbackCongr_cancel
    (congrArg CoGrothendieck.Hom.base equal) (E.module T)
  calc
    _ = (Scheme.Modules.pullbackCongr
          (congrArg CoGrothendieck.Hom.base equal).symm).hom.app (E.module T) ≫
        ((Scheme.Modules.pullbackCongr
          (congrArg CoGrothendieck.Hom.base equal)).hom.app (E.module T) ≫ E.transition r) := by
      rw [he]
    _ = E.transition r := by rw [← Category.assoc, hc, Category.id_comp]

/-- Compatibility alias for `original_transition_composite`; use the snake_case API. -/
@[deprecated original_transition_composite (since := "2026-11-28")]
theorem originalTransitionComposite {F : StackGeometry.SchemePF.{u}}
    (E : ModuleOnStackData F) (hCoh : E.IsCoherent)
    {S U T : CoGrothendieck F} (g : S ⟶ U) (f : U ⟶ T) (r : S ⟶ T)
    (equal : g ≫ f = r) :
    (Scheme.Modules.pullbackCongr (congrArg CoGrothendieck.Hom.base equal).symm).hom.app
        (E.module T) ≫ (Scheme.Modules.pullbackComp g.base f.base).inv.app (E.module T) ≫
      (Scheme.Modules.pullback g.base).map (E.transition f) ≫ E.transition g = E.transition r := by
  exact original_transition_composite E hCoh g f r equal

/-- Two actual source and ambient frame equations give the original
inclusion square after recovering the target structural module. -/
theorem source_frame_ambient {C D : Type*} [Category C] [Category D]
    (H : C ⥤ D) {N V W : C} {M L Z : D}
    (a : M ⟶ H.obj N) (n : N ⟶ V) (j : N ⟶ W) (e : V ≅ W)
    (u : M ⟶ L) (c : L ⟶ H.obj V) (t : H.obj W ⟶ Z) (v : L ⟶ Z)
    (hn : n ≫ e.hom = j) (ha : a ≫ H.map n = u ≫ c)
    (hv : c ≫ H.map e.hom ≫ t = v) :
    a ≫ H.map j ≫ t = u ≫ v := by
  rw [← hn, H.map_comp]
  simp only [← Category.assoc]
  rw [ha]
  simpa only [Category.assoc] using congrArg (u ≫ ·) hv

/-- Compatibility alias for `source_frame_ambient`; use the snake_case API. -/
@[deprecated source_frame_ambient (since := "2026-11-28")]
theorem sourceFrameAmbient {C D : Type*} [Category C] [Category D]
    (H : C ⥤ D) {N V W : C} {M L Z : D}
    (a : M ⟶ H.obj N) (n : N ⟶ V) (j : N ⟶ W) (e : V ≅ W)
    (u : M ⟶ L) (c : L ⟶ H.obj V) (t : H.obj W ⟶ Z) (v : L ⟶ Z)
    (hn : n ≫ e.hom = j) (ha : a ≫ H.map n = u ≫ c)
    (hv : c ≫ H.map e.hom ≫ t = v) :
    a ≫ H.map j ≫ t = u ≫ v := by
  exact source_frame_ambient H a n j e u c t v hn ha hv

end SHIGURE.StackQuantities.ResidualPieceSources
