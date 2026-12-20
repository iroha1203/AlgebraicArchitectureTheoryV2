import Formal.SHIGURE.Part5.Spectral.TestSections

/-!
# 定理D.8・16.32　近傍上での根スキームの同定

## Implementation notes

試験射を制限してから根を取る場合と、根を取ってから小 site に制限する場合を、
同じ引き戻しの二つの表示として比較する。両射影への式を残し、試験射と面の双方に使う。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {G : SchemePF.{u}} {P : ObjectProperty (CoGrothendieck G)}
  (p : ∀ Y : P.FullSubcategory, Polynomial Γ(Y.obj.base, ⊤))
  (hp : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), (p Y).map f.hom.base.appTop.hom = p X)
  (stable : ∀ (Y : P.FullSubcategory) (U : Y.obj.base.Etale),
    P (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom))
  (Y : P.FullSubcategory) (U : Y.obj.base.Etale)

/-- 定理D.8 の試験対象の制限における根スキームと順像の計算に使うスキームの同型。 -/
def aboveIso : (roots p hp).obj (restrict stable Y U) ≅ above (display p Y) U :=
  (roots_isPullback p hp (arrow stable Y U)).flip.isoPullback

/-- 定理D.8 の近傍への射影との整合。 -/
theorem aboveIso_fst :
    (aboveIso p hp stable Y U).hom ≫ changeFst (display p Y) U =
      display p (restrict stable Y U) :=
  (roots_isPullback p hp (arrow stable Y U)).flip.isoPullback_hom_fst

/-- 定理D.8 の根スキームへの射影との整合。 -/
theorem aboveIso_snd :
    (aboveIso p hp stable Y U).hom ≫ (overBase ((change (display p Y)).obj U)).hom =
      (roots p hp).map (arrow stable Y U) :=
  (roots_isPullback p hp (arrow stable Y U)).flip.isoPullback_hom_snd

/-- 定理D.8 の逆同型を近傍に射影する式。 -/
theorem aboveIso_inv_fst :
    (aboveIso p hp stable Y U).inv ≫ display p (restrict stable Y U) = changeFst (display p Y) U :=
  (roots_isPullback p hp (arrow stable Y U)).flip.isoPullback_inv_fst

/-- 定理D.8 の逆同型を根スキームに射影する式。 -/
theorem aboveIso_inv_snd :
    (aboveIso p hp stable Y U).inv ≫ (roots p hp).map (arrow stable Y U) =
      (overBase ((change (display p Y)).obj U)).hom :=
  (roots_isPullback p hp (arrow stable Y U)).flip.isoPullback_inv_snd

end SHIGURE.Diagnostic.Tests
