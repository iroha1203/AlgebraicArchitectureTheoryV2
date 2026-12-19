import Formal.SHIGURE.Part5.Diagnostics.GlueArea
import Mathlib.Data.Finset.Max

/-!
# 命題16.10　同時合流のセルごとの増大列

## Implementation notes

集合をセルごとに取り、各ブロックの可視性を別の点で判定する。同一点を要求すると実際の交差の成分を失う。空部分集合を次数 0 に置き、空の添字集合で和集合の座標が生じないよう全次数で非空性を要求する。
-/

open Finset
open scoped Classical
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι Λ T : Type*} [CommRing Λ]

/-- 命題16.10 の各セルの支持 s から見える合流添字。有限個の値の領域を A とする。 -/
def blocks [Fintype ι] (A : ι → Set T) (s : Set T) : Finset ι :=
  univ.filter (fun i => ∃ t ∈ s, t ∈ A i)

/-- 命題16.10 の添字の判定。各値について定義16.1 の可視性を使う。 -/
theorem mem_blocks [Fintype ι] (A : ι → Set T) (s : Set T) (i : ι) :
    i ∈ blocks A s ↔ ∃ t ∈ s, t ∈ A i := by simp [blocks]

/-- 命題16.10 の増大列の添字。C はセルが見えるブロック全体、n は交差に使う個数。 -/
abbrev Index (C : Finset ι) (n : ℕ) :=
  {S : Finset ι // S ⊆ C ∧ S.card = n ∧ C.Nonempty}

/-- 命題16.10 の一セルの関数加群。係数は定義16.1 の可換環。 -/
abbrev Row (C : Finset ι) (n : ℕ) (Λ : Type*) := Index C n → Λ

/-- 命題16.10 の一セルの座標を全有限部分集合の関数に零延長する。 -/
def eval {C : Finset ι} {n : ℕ} (z : Row C n Λ) (S : Finset ι) : Λ :=
  if h : S ⊆ C ∧ S.card = n ∧ C.Nonempty then z ⟨S,h⟩ else 0

/-- 命題16.10 の零延長は元の添字上の座標を保存する。 -/
theorem eval_index {C : Finset ι} {n : ℕ} (z : Row C n Λ) (S : Index C n) :
    eval z S.val = z S := dif_pos S.property

/-- 命題16.10 の零延長。部分集合・個数・非空性の条件を満たさないときに消える。 -/
theorem eval_eq_zero_of_not_index {C : Finset ι} {n : ℕ} (z : Row C n Λ) (S : Finset ι)
    (h : ¬ (S ⊆ C ∧ S.card = n ∧ C.Nonempty)) : eval z S = 0 := dif_neg h

/-- 命題16.10 の零延長は係数環上の関数の加法を保つ。 -/
theorem eval_add {C : Finset ι} {n : ℕ} (z y : Row C n Λ) :
    eval (z + y) = eval z + eval y := by
  funext S
  simp only [eval, Pi.add_apply]
  split <;> simp

/-- 命題16.10 の零延長は係数環のスカラー倍を保つ。 -/
theorem eval_smul {C : Finset ι} {n : ℕ} (a : Λ) (z : Row C n Λ) :
    eval (a • z) = a • eval z := by
  funext S
  simp only [eval, Pi.smul_apply]
  split <;> simp

variable [LinearOrder ι]

/-- 命題16.10 の交代和。添字を右から数え、二つの値のとき左から右を引く。 -/
def alt (f : Finset ι → Λ) (S : Finset ι) : Λ :=
  ∑ i ∈ S, (-1 : Λ) ^ (S.filter (i < ·)).card * f (S.erase i)

/-- 命題16.10 の交代和の符号は、除いた添字より大きい添字の個数から決まる。 -/
theorem alt_eq_sum (f : Finset ι → Λ) (S : Finset ι) :
    alt f S = ∑ i ∈ S, (-1 : Λ) ^ (S.filter (i < ·)).card * f (S.erase i) := rfl

/-- 命題16.10 の空添字に対する交代和は零となる。 -/
theorem alt_empty (f : Finset ι → Λ) : alt f ∅ = 0 := by
  rw [alt_eq_sum, sum_empty]

/-- 命題16.10 の交代微分。各交差から一添字を除いた交差上の値を使う。 -/
def delta (C : Finset ι) (n : ℕ) (Λ : Type*) [CommRing Λ] :
    Row C n Λ →ₗ[Λ] Row C (n+1) Λ where
  toFun z S := alt (eval z) S.val
  map_add' z y := by
    funext S
    have e : eval (z + y) = eval z + eval y := by
      funext U
      simp only [eval, Pi.add_apply]
      split <;> simp
    simp [alt,e,mul_add,sum_add_distrib]
  map_smul' a z := by
    funext S
    have e : eval (a • z) = a • eval z := by
      funext U
      simp only [eval, Pi.smul_apply]
      split <;> simp
    simp only [e, alt, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end SHIGURE.Diagnostic.Confluence
