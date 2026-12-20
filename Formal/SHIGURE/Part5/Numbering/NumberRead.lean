import Formal.SHIGURE.Part5.Numbering.NumberChart
import Formal.SHIGURE.Part5.Numbering.NumberRootLocal

/-!
# 命題D.9・定理16.32　局所自明化の随伴と切断の読み取り

## Implementation notes

逆像上で作った定数層への同型を随伴で元の site に移し、各試験スキームでの値を求める。
制限と基底変更の順序を入れ替えることで、厚み上の切断にも同じ読み取り式を適用できる。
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
open SHIGURE.FiniteRoot
variable {Z : Scheme.{u}} (p : Z ⟶ U) (i : R ⟶ Z) (hi : i ≫ p = q)
  [IsClosedImmersion i] (hn : IsNilpotent i.ker)
  {A : Type u} [CommRing A] {P : Polynomial A}
  {j : Z ⟶ Spec (.of (AdjoinRoot P))} {t : U ⟶ Spec (.of A)}
  (hP : P.Monic) (h : IsPullback j p (FiniteRoot.projection P) t)

/-- 命題D.9 の置換加群での表示。根の指定部分への制限、番号付けの成分への
比較、各枝での評価を合成する。 -/
def readAdj : direct p Λ ⟶ ((change p₀).sheafPushforwardContinuous (ModuleCat.{u+1} Λ)
      U.smallEtaleTopology (component x (forget q n) w₀).toScheme.smallEtaleTopology).obj (locallyConstantModuleSheafOf (component x (forget q n) w₀).toScheme Λ (Fiber x q → Λ)) :=
  restriction p q Λ i hi ≫ compareAdj (IsPullback.of_hasPullback p₀ q).flip Λ ≫
    ((change p₀).sheafPushforwardContinuous (ModuleCat.{u+1} Λ)
      U.smallEtaleTopology (component x (forget q n) w₀).toScheme.smallEtaleTopology).map (splitIso q n x e Λ).hom

/-- 命題D.9 の読み取りは有限根スキームの局所自明化の随伴に一致する。
補題D.6 のモニック性と冪零閉埋め込みは逆像上での同型のために使う。 -/
theorem homEquiv_rootLocalIso :
    ((change p₀).sheafAdjunctionContinuous (ModuleCat.{u+1} Λ)
      U.smallEtaleTopology (component x (forget q n) w₀).toScheme.smallEtaleTopology).homEquiv _ _
      ((rootLocalIso q n x e Λ p i hi hn hP h).hom ≫
        (constantModuleSheafIsoOf (component x (forget q n) w₀).toScheme Λ (Fiber x q → Λ)).hom) = readAdj q n x e Λ p i hi := by
  let hp := (IsPullback.of_hasPullback p₀ p).flip
  let hq := (IsPullback.of_hasPullback p₀ q).flip
  have eq : (rootLocalIso q n x e Λ p i hi hn hP h).hom =
      (compare hp Λ ≫ (restrictIso q Λ p i hi hn p₀).hom) ≫
        (splitIso q n x e Λ).hom ≫ (constantModuleSheafIsoOf (component x (forget q n) w₀).toScheme Λ (Fiber x q → Λ)).inv := by
    rw [Category.assoc]
    rfl
  rw [eq, Category.assoc, Category.assoc (splitIso q n x e Λ).hom, Iso.inv_hom_id, Category.comp_id,
    restrictIso_hom, ← restriction_compare_pullback hp hq i hi Λ,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_left,
    homEquiv_compare, Category.assoc]
  rfl

omit [IsClosedImmersion i] in
/-- 命題D.9 の切断の読み取り公式。試験スキーム上で対応する根を評価する。 -/
theorem readAdj_apply (T : U.Etale) (f : LocallyConstant (above p T) (ULift.{u+1} Λ))
    (z : above p₀ T) (y : Fiber x q) :
    ((show LocallyConstant (above p₀ T) (ULift.{u+1} (Fiber x q → Λ)) from
      (readAdj q n x e Λ p i hi).val.app (op T) f) z).down y =
      (f (restrictionAbove p q i hi T (chart q n x e T y z))).down :=
  splitIso_apply q n x e Λ ((change p₀).obj T)
    ((compareAdj (IsPullback.of_hasPullback p₀ q).flip Λ).val.app (op T)
      ((restriction p q Λ i hi).val.app (op T) f)) z y

end SHIGURE.Diagnostic.Numbering
