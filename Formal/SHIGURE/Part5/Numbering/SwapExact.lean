import Formal.SHIGURE.Part5.Numbering.SwapAction
import Mathlib.Algebra.Exact

/-!
# 例D.10　交換作用の不変部分を取る操作の完全性

## Implementation notes

例D.10 の交換と可換する写像を `Function.Semiconj` で表し、
二根上の関数加群を含む任意の診断係数加群に `LinearMap.restrict` を適用する。
不変な原像を選ぶ必要があるのは像への所属を示すときだけなので、
全射や短完全列をひとまとめに仮定せず、任意の原像を平均する。
交換の二乗が恒等という条件も、原像を平均する加群だけに課す。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Swap

variable {Λ M N P : Type*} [Ring Λ]
  [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
  [AddCommGroup P] [Module Λ P]
  {τ : Module.End Λ M} {σ : Module.End Λ N} {ρ : Module.End Λ P}

/-- 例D.10 の同変性 `hf` によって、線形写像を両側の不変部分に制限する。 -/
def fixedMap (f : M →ₗ[Λ] N) (hf : Function.Semiconj f τ σ) : fixed τ →ₗ[Λ] fixed σ :=
  f.restrict fun x hx => (mem_fixed σ _).mpr <|
    (hf x).symm.trans (congrArg f ((mem_fixed τ x).mp hx))

/-- 例D.10 の同変写像に対する `fixedMap` の値を、元の加群で計算する API。 -/
theorem fixedMap_apply (f : M →ₗ[Λ] N) (hf : Function.Semiconj f τ σ) (x : fixed τ) :
    (fixedMap f hf x : N) = f x := rfl

variable {f : M →ₗ[Λ] N} {g : N →ₗ[Λ] P}

/-- 例D.10 の完全性のうち、同変な単射の制限は任意の診断係数で単射になる。 -/
theorem fixedMap_injective (hf : Function.Semiconj f τ σ) (hinj : Function.Injective f) :
    Function.Injective (fixedMap f hf) := by
  intro x y h
  exact Subtype.ext (hinj (congrArg Subtype.val h))

variable [Invertible (2 : Λ)]

/-- 例D.10 の平均の補題。係数で 2 が可逆なら、交換の対合性と同変性により、
不変な元の任意の原像から不変な原像を構成できる。 -/
theorem mem_range_fixedMap_iff (hτ : Function.Involutive τ) (hf : Function.Semiconj f τ σ)
    (y : fixed σ) : y ∈ Set.range (fixedMap f hf) ↔ (y : N) ∈ Set.range f := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, (fixedMap_apply f hf x).symm⟩
  · rintro ⟨x, hx⟩
    have havg : (⅟2 : Λ) • (x + τ x) ∈ fixed τ := by
      rw [mem_fixed, map_smul, map_add, hτ x, add_comm (τ x)]
    refine ⟨⟨_, havg⟩, Subtype.ext ?_⟩
    change f ((⅟2 : Λ) • (x + τ x)) = (y : N)
    rw [map_smul, map_add, hf x, hx, (mem_fixed σ _).mp y.property, smul_add,
      invOf_two_smul_add_invOf_two_smul]

/-- 例D.10 の全射保存。交換と可換する全射に、2 の可逆性による平均の補題を適用する。 -/
theorem fixedMap_surjective (hτ : Function.Involutive τ) (hf : Function.Semiconj f τ σ)
    (hsurj : Function.Surjective f) : Function.Surjective (fixedMap f hf) :=
  fun y => (mem_range_fixedMap_iff hτ hf y).mpr (hsurj y)

/-- 例D.10 の完全性。係数で 2 が可逆なら、交換と可換する完全な二射の列は
不変部分への制限後にも中項で完全である。 -/
theorem fixedMap_exact (hτ : Function.Involutive τ) (hf : Function.Semiconj f τ σ)
    (hg : Function.Semiconj g σ ρ) (hex : Function.Exact f g) :
    Function.Exact (fixedMap f hf) (fixedMap g hg) := by
  intro y
  rw [mem_range_fixedMap_iff hτ hf, ← hex (y : N)]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end SHIGURE.Diagnostic.Swap
