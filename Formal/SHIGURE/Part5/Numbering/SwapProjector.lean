import Formal.SHIGURE.Part5.Numbering.SwapAction
import Mathlib.LinearAlgebra.Projection

/-!
# 例D.10　診断係数で 2 が可逆なときの交換作用の分解

## Implementation notes

例D.10 の診断係数環 Λ での可逆性を `Invertible (2 : Λ)` と書く。
一般の環では自己準同型の任意のスカラー倍が線形とは限らない。
そこで各元の像に 2 の逆元を作用させ、その中心性から線形性を示す。
体上の固有空間分解は係数環を制限するため、加群の自己準同型環で
二射影を計算し、`LinearMap.IsProj` から相補性と有限直和の積表示を得る。
一般の加群に対する対合の仮定は、二根の置換加群では `exchange_involutive` が与える。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Swap

variable {Λ M : Type*} [Ring Λ] [Invertible (2 : Λ)] [AddCommGroup M] [Module Λ M]
  (τ : Module.End Λ M)

/-- 例D.10 の両射影に共通する半分の計算。2 の可逆性から逆元も全係数と可換になる。 -/
private def halve : Module.End Λ M where
  toFun x := (⅟2 : Λ) • τ x
  map_add' x y := by rw [map_add, smul_add]
  map_smul' r x := by
    have h : (⅟2 : Λ) * r = r * ⅟2 := Commute.invOf_left ((2 : ℕ).cast_commute r)
    rw [map_smul, RingHom.id_apply, ← mul_smul, ← mul_smul, h]

/-- 例D.10 の診断係数で 2 の逆元を使った平均作用素。 -/
def fixedProj : Module.End Λ M := halve (1 + τ)

/-- 例D.10 の同じ係数で差の半分を取る作用素。 -/
def antiProj : Module.End Λ M := halve (1 - τ)

/-- 例D.10 の平均作用素を元に適用する API。対合性は不要。 -/
theorem fixedProj_apply (x : M) : fixedProj τ x = (⅟2 : Λ) • (x + τ x) := rfl

/-- 例D.10 の差の作用素を元に適用する API。対合性は不要。 -/
theorem antiProj_apply (x : M) : antiProj τ x = (⅟2 : Λ) • (x - τ x) := rfl

/-- 例D.10 の二作用素の和は 2 の可逆性だけで恒等になる。 -/
theorem fixedProj_add_antiProj : fixedProj τ + antiProj τ = 1 := by
  ext x
  rw [LinearMap.add_apply, fixedProj_apply, antiProj_apply, smul_add, smul_sub,
    add_add_sub_cancel, invOf_two_smul_add_invOf_two_smul, Module.End.one_apply]

/-- 例D.10 の平均の核を反対称部分と同定する API。2 の可逆性で分母を払う。 -/
theorem ker_fixedProj : LinearMap.ker (fixedProj τ) = anti τ := by
  ext x
  rw [LinearMap.mem_ker, fixedProj_apply, invOf_smul_eq_iff, smul_zero, mem_anti,
    eq_neg_iff_add_eq_zero, add_comm]

section Involution
variable (hτ : Function.Involutive τ)
include hτ

/-- 例D.10 の交換の対合性により、平均は不変部分への射影となる。 -/
theorem isProj_fixedProj : LinearMap.IsProj (fixed τ) (fixedProj τ) := by
  constructor
  · intro x
    rw [mem_fixed, fixedProj_apply, map_smul, map_add, hτ x, add_comm]
  · intro x hx
    rw [fixedProj_apply, (mem_fixed τ x).mp hx, smul_add, invOf_two_smul_add_invOf_two_smul]

/-- 例D.10 の交換の対合性により、差の半分は反対称部分への射影となる。 -/
theorem isProj_antiProj : LinearMap.IsProj (anti τ) (antiProj τ) := by
  constructor
  · intro x
    rw [mem_anti, antiProj_apply, map_smul, map_sub, hτ x, ← smul_neg, neg_sub]
  · intro x hx
    rw [antiProj_apply, (mem_anti τ x).mp hx, sub_neg_eq_add, smul_add,
      invOf_two_smul_add_invOf_two_smul]

/-- 例D.10 の主張。対合の二射影は冪等で、両順序の積が消える。 -/
theorem orthogonal_idempotents :
    IsIdempotentElem (fixedProj τ) ∧ IsIdempotentElem (antiProj τ) ∧
      fixedProj τ * antiProj τ = 0 ∧ antiProj τ * fixedProj τ = 0 := by
  have h := (isProj_fixedProj τ hτ).isIdempotentElem
  refine ⟨h, (isProj_antiProj τ hτ).isIdempotentElem, ?_⟩
  have he : antiProj τ = 1 - fixedProj τ := eq_sub_of_add_eq' (fixedProj_add_antiProj τ)
  rw [he, mul_sub, sub_mul, mul_one, one_mul, h.eq, sub_self]
  exact ⟨rfl, rfl⟩

/-- 例D.10 の内部直和。対合の平均への射影とその核は相補的。 -/
theorem isCompl_fixed_anti : IsCompl (fixed τ) (anti τ) := by
  rw [← ker_fixedProj τ]
  exact (isProj_fixedProj τ hτ).isCompl

end Involution

/-- 例D.10 の内部直和を二項の積で表す同型。逆写像は二成分の加法。 -/
def decompose (hτ : Function.Involutive τ) : M ≃ₗ[Λ] (fixed τ × anti τ) :=
  (Submodule.prodEquivOfIsCompl _ _ (isCompl_fixed_anti τ hτ)).symm

variable (hτ : Function.Involutive τ)

/-- 例D.10 の対合の直和同型で、二成分は本文の二つの射影そのもの。 -/
theorem decompose_apply (x : M) :
    decompose τ hτ x =
      (⟨fixedProj τ x, (isProj_fixedProj τ hτ).map_mem x⟩,
       ⟨antiProj τ x, (isProj_antiProj τ hτ).map_mem x⟩) := by
  apply (decompose τ hτ).eq_symm_apply.mp
  exact (DFunLike.congr_fun (fixedProj_add_antiProj τ) x).symm

/-- 例D.10 の対合の直和同型の逆写像を計算する API。 -/
theorem decompose_symm_apply (p : fixed τ × anti τ) :
    (decompose τ hτ).symm p = p.1.val + p.2.val := rfl

/-- 例D.10 の二根の置換加群の直和分解。交換の対合性は二度の番号交換で解消する。 -/
theorem decompose_exchange (x : Bool → Λ) (i : Bool) :
    let p := decompose (exchange Λ) (exchange_involutive Λ) x
    (p.1.val i, p.2.val i) =
      ((⅟2 : Λ) * (x i + x (!i)), (⅟2 : Λ) * (x i - x (!i))) := by
  rw [decompose_apply]
  rfl

end SHIGURE.Diagnostic.Swap
