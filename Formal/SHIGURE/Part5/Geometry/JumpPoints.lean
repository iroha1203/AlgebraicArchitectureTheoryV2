import Formal.SHIGURE.Part5.Geometry.JumpDimension

/-!
# 例16.11　同じ二つの幾何点での増加と減少

## Implementation notes

基礎環から幾何点の体への係数射を一つ固定し、変数の像だけを変える。
多項式の値だけでは茎を取れないため、評価準同型に `Spec.map` を施して
二つの診断に共通の点を作る。基礎環にも Ω を取る場合は `RingHom.id Ω` を使える。
二点間の特殊化射は用いない。
-/

open CategoryTheory AlgebraicGeometry CommRingCat Polynomial SHIGURE.SmallEtale
noncomputable section
namespace SHIGURE.Diagnostic.Jump

variable {k Ω : Type} [CommRing k] [Field Ω] (φ : k →+* Ω)

/-- 例16.11 の基底上の Ω 値点。φ は点の係数への制限、t は変数の像を指定する。 -/
def parameterPoint (t : Ω) : Spec (.of Ω) ⟶ Spec (.of k[X]) :=
  Spec.map (ofHom (eval₂RingHom φ t))

/-- 例16.11 の `parameterPoint` の API。補題D.1 の係数準同型として元の評価を復元する。 -/
theorem atPoint_parameterPoint (t : Ω) :
    atPoint (parameterPoint φ t) = eval₂RingHom φ t := by
  unfold atPoint parameterPoint
  rw [Spec.preimage_map]
  rfl

/-- 例16.11 の `parameterPoint` の API。点の座標は指定したパラメータに等しい。 -/
theorem atPoint_parameterPoint_X (t : Ω) :
    atPoint (parameterPoint φ t) X = t := by
  rw [atPoint_parameterPoint, coe_eval₂RingHom, eval₂_X]

/-- 例16.11 の両配置の一次診断次元を、一と零で同時に計算する。
Ω の代数閉性は定理16.9 の幾何点の条件、Λ は例16.11 の次元を測る独立な係数体。
一と零の判定は `atPoint_parameterPoint_X` で解消する。 -/
theorem finrank_fibers_one_zero [IsAlgClosed Ω] (Λ : Type) [Field Λ] :
    Module.finrank Λ ((riseFiber Λ (parameterPoint φ 1)).homology 1) = 0 ∧
    Module.finrank Λ ((riseFiber Λ (parameterPoint φ 0)).homology 1) = 1 ∧
    Module.finrank Λ ((fallFiber Λ (parameterPoint φ 1)).homology 1) = 2 ∧
    Module.finrank Λ ((fallFiber Λ (parameterPoint φ 0)).homology 1) = 1 := by
  classical
  have h₁ : atPoint (parameterPoint φ 1) X ≠ 0 :=
    (atPoint_parameterPoint_X φ 1).trans_ne one_ne_zero
  have h₀ := atPoint_parameterPoint_X φ 0
  exact ⟨(finrank_riseFiber Λ _).trans (if_neg h₁), (finrank_riseFiber Λ _).trans (if_pos h₀),
    (finrank_fallFiber Λ _).trans (if_neg h₁), (finrank_fallFiber Λ _).trans (if_pos h₀)⟩

end SHIGURE.Diagnostic.Jump
