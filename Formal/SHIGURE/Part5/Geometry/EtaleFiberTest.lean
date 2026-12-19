import Formal.SHIGURE.Part5.Geometry.EtaleFiber
import Formal.SHIGURE.Part5.Geometry.EtalePointTest

/-!
# 補題D.1　定数切断と幾何ファイバーの空性

## Implementation notes

恒等射のファイバーには指定した点自身があるので、整数の異なる定数を評価して区別できる。空の根族のファイバーではこの判定はできず、すべての値が一致する。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)
variable {Z : Scheme.{u}} (p : Z ⟶ B) (Λ : Type u) [Ring Λ]

variable [IsSepClosed Ω]

/-- 補題D.1 の順像の恒等近傍での定数切断の評価。 -/
theorem read_constant (a : Λ) :
    readFiber x p Λ (germ x (direct p Λ).val (whole B) (wholeLift x)
      (LocallyConstant.const (above p (whole B)) (ULift.up a : ULift.{u+1} Λ))) =
        LocallyConstant.const ↥(pullback x p) (ULift.up a : ULift.{u+1} Λ) := by
  rw [← ModuleCat.comp_apply, germ_readFiber]
  rfl

/-- 補題D.1 の恒等射での非零例。値 1 の芽は幾何点で零にならない。 -/
theorem read_constant_ne [Nontrivial Λ] :
    readFiber x (𝟙 B) Λ (germ x (direct (𝟙 B) Λ).val (whole B) (wholeLift x)
      (LocallyConstant.const (above (𝟙 B) (whole B)) (ULift.up (1 : Λ) : ULift.{u+1} Λ))) ≠ 0 := by
  rw [read_constant]
  let t := pullback.lift (𝟙 _) x (by simp)
    (f := x) (g := 𝟙 B)
  intro he
  exact one_ne_zero (congrArg (fun f : LocallyConstant ↥(pullback x (𝟙 B)) (ULift.{u+1} Λ) =>
    (f (t (IsLocalRing.closedPoint Ω))).down) he : (1 : Λ) = 0)

/-- 補題D.1 の空族。根スキームが空ならばどの芽の評価も零となる。 -/
theorem read_empty [IsEmpty Z] (s : stalk x (direct p Λ).val) :
    readFiber x p Λ s = 0 := by
  apply LocallyConstant.ext
  intro t
  exact isEmptyElim (pullback.snd x p t)

end SHIGURE.SmallEtale
