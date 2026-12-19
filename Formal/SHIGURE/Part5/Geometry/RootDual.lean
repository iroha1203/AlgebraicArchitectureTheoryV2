import Formal.SHIGURE.Part5.Geometry.RootPolynomial

/-!
# 補題D.1・D.6　双対数環と空族

## Implementation notes

双対数環を同じ商代数で作る。幾何点で一致する二つの読み出しが基底環で異なることを確認するには、値の一致だけでなく商の生成元の非零性も必要になる。
-/

open Polynomial
noncomputable section
namespace SHIGURE.FiniteRoot
variable {A B Ω : Type*} [CommRing A] [CommRing B] [Field Ω]

variable (k : Type*) [CommRing k]

/-- 補題D.1 の双対数環 k[ε]/(ε²)。 -/
abbrev Dual := AdjoinRoot (X ^ 2 : k[X])

/-- 補題D.1 の二つ目の読み出し ε。 -/
def epsilon : Dual k := AdjoinRoot.root (X ^ 2 : k[X])

/-- 補題D.1 の冪零元。定義関係は二乗の消滅である。 -/
theorem epsilon_sq : epsilon k ^ 2 = 0 := by
  rw [epsilon, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- 補題D.1 の基底上で ε と零は区別される。係数環の非自明性を用いる。 -/
theorem epsilon_ne_zero [Nontrivial k] : epsilon k ≠ 0 := by
  rw [epsilon, ← AdjoinRoot.mk_X]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X.pow 2) X_ne_zero
  simp

/-- 補題D.1 のすべての幾何点で ε が零に写る。値域が体であれば十分。 -/
theorem map_epsilon (b : Dual k →+* Ω) : b (epsilon k) = 0 :=
  eq_zero_of_pow_eq_zero (n := 2) (by rw [← map_pow, epsilon_sq, map_zero])

/-- 補題D.1 の読み出し 0 と ε の族。 -/
def pair : Bool → Dual k
  | false => 0
  | true => epsilon k

/-- 補題D.1 の正負例。二つの異なる読み出しから幾何点では一つの値だけを得る。 -/
theorem pair_test (b : Dual k →+* Ω) :
    pair k true ≠ pair k false ∧ values (split (pair k)) b = {0} := by
  letI : Nontrivial k := (b.comp (AdjoinRoot.of _)).domain_nontrivial
  refine ⟨epsilon_ne_zero k, ?_⟩
  rw [values_split]
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    cases i
    · exact map_zero b
    · exact map_epsilon k b
  · rintro (rfl : x = 0)
    exact ⟨false,map_zero b⟩

/-- 補題D.1 の空の読み出しでは幾何点の根はない。 -/
theorem values_empty {I : Type*} [Fintype I] [IsEmpty I] (f : I → A) (b : A →+* Ω) :
    values (split f) b = ∅ := by
  rw [values_split]
  exact Set.range_eq_empty _

end SHIGURE.FiniteRoot
