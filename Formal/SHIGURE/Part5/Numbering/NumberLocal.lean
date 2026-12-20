import Formal.SHIGURE.Part5.Numbering.NumberLabel
import Formal.SHIGURE.Part5.Numbering.NumberTrivial

/-!
# 命題D.9・定理16.32　置換加群局所系の局所自明化

## Implementation notes

成分上で分裂した根スキームの順像を、全幾何ファイバーから係数環への関数を値とする
定数層に同定する。後で遷移を比較するため、局所定数関数を値とする表示も残す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q) [ConnectedSpace U]

local notation "w₀" => based q n x e
local notation "p₀" => componentMap x (forget q n) w₀
open SHIGURE.SmallEtale Opposite
variable [IsAlgClosed Ω] (Λ : Type u) [Ring Λ]
attribute [local instance] hasSheafifyModule

/-- 命題D.9 の固定した成分上での分裂同型。根集合の有限性は有限射から従う。 -/
def splitIso :
    direct (pullback.fst p₀ q) Λ ≅
      locallyConstantModuleSheafOf _ Λ (Fiber x q → Λ) :=
  letI := finite_fiber x q
  trivialization _ Λ (sheet q n x e) (sheet_fst q n x e) (sheet_partition q n x e)

/-- 命題D.9 の置換加群への同型は各根の切断に沿って値を取る。 -/
theorem splitIso_apply (T : (component x (forget q n) w₀).toScheme.Etale)
    (f : LocallyConstant (above (pullback.fst p₀ q) T) (ULift.{u+1} Λ))
    (z : (overBase T).left) (y : Fiber x q) :
    ((show LocallyConstant (overBase T).left (ULift.{u+1} (Fiber x q → Λ)) from
      (splitIso q n x e Λ).hom.val.app (op T) f) z).down y =
        (f (aboveSection _ (sheet q n x e y) (sheet_fst q n x e y) T z)).down :=
  letI := finite_fiber x q
  trivialization_apply _ Λ (sheet q n x e) (sheet_fst q n x e) (sheet_partition q n x e) T f z y

/-- 命題D.9 の成分上での置換加群の定数層への同型。 -/
def splitConstantIso :
    direct (pullback.fst p₀ q) Λ ≅
      (constantSheaf _ (ModuleCat.{u+1} Λ)).obj
        (ModuleCat.of Λ (ULift.{u+1} (Fiber x q → Λ))) :=
  splitIso q n x e Λ ≪≫ (constantModuleSheafIsoOf _ Λ (Fiber x q → Λ)).symm

end SHIGURE.Diagnostic.Numbering
