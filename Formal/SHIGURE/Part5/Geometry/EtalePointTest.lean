import Formal.SHIGURE.Part5.Geometry.EtaleGerm
import Formal.SHIGURE.Part5.Geometry.RootScheme

/-!
# 補題D.1　恒等近傍と空の根族

## Implementation notes

小 étale site の恒等近傍で茎への射を評価する。対照例には補題D.1 の空族の根スキームを使い、その構造射を経由する幾何点が存在しないことを確認する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)

/-- 補題D.1 の基底自体を近傍として使う。 -/
def whole (B : Scheme.{u}) : B.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 B) (inferInstanceAs (Etale (𝟙 B)))

/-- 補題D.1 の恒等近傍への持ち上げ。 -/
def wholeLift : (lifts x).obj (whole B) :=
  liftTo x _ x (Category.comp_id _)

/-- 補題D.1 の恒等近傍で元の幾何点を得る。 -/
theorem arrow_whole : arrow x (wholeLift x) = x := rfl

/-- 補題D.1 の恒等近傍の切断は茎に送ることができ、零切断は零を与える。 -/
theorem germ_whole_zero [IsSepClosed Ω] {Λ : Type*} [Ring Λ]
    (F : B.Etaleᵒᵖ ⥤ ModuleCat.{u+1} Λ) :
    germ x F (whole B) (wholeLift x) 0 = 0 := map_zero _

/-- 補題D.1 の空族の根スキームには幾何点を持ち上げられない。 -/
theorem no_lift_empty {A : Type u} [CommRing A] {I : Type*} [Fintype I] [IsEmpty I]
    (f : I → A) (p : Spec (.of Ω) ⟶ Spec (.of (AdjoinRoot (FiniteRoot.split f)))) : False :=
  (FiniteRoot.isEmpty_spec_split f).false (p (IsLocalRing.closedPoint Ω))

end SHIGURE.SmallEtale
