import Mathlib.RingTheory.AdjoinRoot

/-!
# 補題D.1・D.6　根代数と幾何点の値集合

## Implementation notes

一般のモニック多項式の商代数に一次因子の積を代入して補題D.1 を扱う。冪零元や重根を除いてから代数を定義すると閉埋込みを比較できない。そこで代数にはすべての因子を残し、幾何点での値を読む段階で集合を使う。
-/

open Polynomial
noncomputable section
namespace SHIGURE.FiniteRoot
variable {A B Ω : Type*} [CommRing A] [CommRing B] [Field Ω]

/-- 補題D.1 の有限族の根を与えるモニック多項式。空族は空積を取る。 -/
def split {I : Type*} [Fintype I] (f : I → A) : A[X] :=
  ∏ i, (X - C (f i))

/-- 補題D.1 の根多項式では各添字の一次因子を重複を含めて掛け合わせる。 -/
theorem split_eq_prod {I : Type*} [Fintype I] (f : I → A) :
    split f = ∏ i, (X - C (f i)) := rfl

/-- 補題D.1 の空の読み出しに対応する多項式は定数 1 である。 -/
theorem split_empty {I : Type*} [Fintype I] [IsEmpty I] (f : I → A) :
    split f = 1 := by simp [split_eq_prod]

/-- 補題D.1 の一次因子はすべてモニックであり、重複を許す。 -/
theorem split_monic {I : Type*} [Fintype I] (f : I → A) : (split f).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (f i)

/-- 補題D.1 の係数変更。全因子を同じ環準同型で送る。 -/
theorem split_map {I : Type*} [Fintype I] (f : I → A) (g : A →+* B) :
    (split f).map g = split (g ∘ f) := by
  simp [split, Polynomial.map_prod]

/-- 補題D.6 の根代数の有限自由性。次数零の場合も空基底を許す。 -/
theorem finite_free {P : A[X]} (h : P.Monic) :
    Module.Finite A (AdjoinRoot P) ∧ Module.Free A (AdjoinRoot P) :=
  ⟨h.finite_adjoinRoot, h.free_adjoinRoot⟩

/-- 補題D.6 の幾何点 b での相異なる根。基底変更と制限のため集合として取る。 -/
def values (P : A[X]) (b : A →+* Ω) : Set Ω := {x | (P.map b).eval x = 0}

/-- 補題D.6 の幾何点での根の判定。係数変更してから評価する。 -/
theorem mem_values {P : A[X]} {b : A →+* Ω} {x : Ω} :
    x ∈ values P b ↔ (P.map b).eval x = 0 := Iff.rfl

/-- 補題D.1 の幾何点での根は、相異なる値の集合。空族では空集合となる。 -/
theorem values_split {I : Type*} [Fintype I] (f : I → A) (b : A →+* Ω) :
    values (split f) b = Set.range (b ∘ f) := by
  ext x
  rw [values, Set.mem_setOf, split_map]
  simp [split, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, Set.mem_range]
  exact exists_congr fun _ => eq_comm

/-- 補題D.6 の幾何点の値集合は任意の係数変更と可換。 -/
theorem values_map (P : A[X]) (g : A →+* B) (b : B →+* Ω) :
    values (P.map g) b = values P (b.comp g) := by
  unfold values
  rw [Polynomial.map_map]

/-- 補題D.6 のモニック多項式の整除による根の包含。整除のみで成立する。 -/
theorem values_mono {P Q : A[X]} (h : Q ∣ P) (b : A →+* Ω) :
    values Q b ⊆ values P b := by
  rintro x hx
  obtain ⟨F,rfl⟩ := h
  change (Q.map b).eval x = 0 at hx
  change ((Q * F).map b).eval x = 0
  rw [Polynomial.map_mul, eval_mul, hx, zero_mul]

end SHIGURE.FiniteRoot
