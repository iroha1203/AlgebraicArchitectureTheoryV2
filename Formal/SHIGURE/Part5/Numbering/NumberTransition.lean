import Formal.SHIGURE.Part5.Numbering.NumberRead

/-!
# 命題D.9・定理16.32　置換加群の遷移

## Implementation notes

根の置換は左作用だが、関数の引き戻しは積の順序を反転する。重なり上での
切断の値の比較に合わせ、関数への作用を線形同型とその右作用の法則で表す。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)
  [IsFinite q] [Etale q] {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ U)
  (e : Fin n ≃ Fiber x q)

local notation "w₀" => based q n x e
local notation "p₀" => componentMap x (forget q n) w₀
open SHIGURE.SmallEtale Opposite
section Coefficients
variable (Λ : Type*) [Ring Λ]

/-- 命題D.9 の置換加群の遷移同型。本文の関数の引き戻しを与える。 -/
def permute (γ : group q n x e) : (Fiber x q → Λ) ≃ₗ[Λ] (Fiber x q → Λ) :=
  LinearEquiv.funCongrLeft Λ Λ (monodromy q n x e γ)

/-- 命題D.9 の各座標の値は根の置換に従う。 -/
theorem permute_apply (γ : group q n x e) (f : Fiber x q → Λ) (y : Fiber x q) :
    permute q n x e Λ γ f y = f (monodromy q n x e γ y) := rfl

/-- 命題D.9 の遷移同型の単位元。 -/
theorem permute_one : permute q n x e Λ 1 = LinearEquiv.refl _ _ := by
  ext f y
  rw [permute_apply, map_one]
  rfl

/-- 命題D.9 の遷移同型の積の法則。 -/
theorem permute_mul (γ δ : group q n x e) :
    permute q n x e Λ (γ * δ) = (permute q n x e Λ γ).trans (permute q n x e Λ δ) := by
  ext f y
  rw [permute_apply, map_mul]
  rfl

end Coefficients

variable (Λ : Type u) [Ring Λ] [ConnectedSpace U] [IsAlgClosed Ω] {Z : Scheme.{u}} (p : Z ⟶ U) (i : R ⟶ Z) (hi : i ≫ p = q)
  (T : U.Etale) (f : LocallyConstant (above p T) (ULift.{u+1} Λ))

/-- 命題D.9 の自明化の随伴の切断。根の指定部分を与える射と基底との可換性だけで
読み取りは定義でき、冪零閉埋め込みでは `homEquiv_rootLocalIso` が局所同型と同定する。 -/
def reading : LocallyConstant (above p₀ T) (ULift.{u+1} (Fiber x q → Λ)) :=
  (readAdj q n x e Λ p i hi).val.app (op T) f

/-- 命題D.9・定理16.32 の置換加群局所系。任意の étale 試験スキーム上の切断に対して
成分の重なりの各グラフでの読み取りは対応する置換による引き戻しに等しい。 -/
theorem reading_transition (γ : group q n x e) (z : above p₀ T) :
    (reading q n x e Λ p i hi T f (deckAbove q n x e T γ z)).down =
      permute q n x e Λ γ (reading q n x e Λ p i hi T f z).down := by
  funext y
  rw [permute_apply, reading, readAdj_apply, readAdj_apply, ← Scheme.Hom.comp_apply (deckAbove q n x e T γ),
    deckAbove_chart]

end SHIGURE.Diagnostic.Numbering
