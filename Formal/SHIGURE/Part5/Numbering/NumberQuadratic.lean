import Formal.SHIGURE.Part5.Numbering.NumberAffine

/-!
# 例D.10・定理16.32　比較する二つの二次式

## Implementation notes

二つの多項式の係数を任意とし、双対数、Laurent 多項式環、直線の座標環へ同じ評価式を渡す。
幾何ファイバー上の二根という条件は大域切断の計算に使わない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

open Polynomial CommRingCat SHIGURE.FiniteRoot
variable {A B : Type u} [CommRing A] [CommRing B] (a : A)

/-- 例D.10 の分裂する二根の多項式。 -/
def separated : A[X] := X * (X - C a)

/-- 例D.10 の交換される二根および命題D.9 末尾で使う二次式。 -/
def radical : A[X] := X ^ 2 - C a

/-- 例D.10 の分裂する式が補題D.6 のモニック性を満たす。 -/
theorem separated_monic : (separated a).Monic := monic_X.mul (monic_X_sub_C _)

/-- 例D.10 の平方根の式も補題D.6 のモニック性を満たす。 -/
theorem radical_monic : (radical a).Monic := monic_X_pow_sub_C a two_ne_zero

/-- 例D.10 の分裂する式の試験環での判定。整域性は体と Laurent 多項式環で使う。 -/
theorem separated_eval₂ [IsDomain B] (b : A →+* B) (v : B) :
    (separated a).eval₂ b v = 0 ↔ v = 0 ∨ v = b a := by
  simp [separated, sub_eq_zero]

/-- 命題D.9 末尾・例D.10 の平方根の式の試験環での判定。 -/
theorem radical_eval₂ (b : A →+* B) (v : B) :
    (radical a).eval₂ b v = 0 ↔ v ^ 2 = b a := by
  simp [radical, sub_eq_zero]

/-- 例D.10 の分裂する式の全切断。整域上では二つの値で尽くされる。 -/
def separatedSections [IsDomain A] :
    Section (projection (separated a)) ≃ {v : A // v = 0 ∨ v = a} :=
  (affineSections _).trans (Equiv.subtypeEquiv (Equiv.refl _) fun v => by
    simp [separated, sub_eq_zero])

/-- 命題D.9 末尾・例D.10 の平方根と切断の対応。冪零元があっても成り立つ。 -/
def radicalSections :
    Section (projection (radical a)) ≃ {v : A // v ^ 2 = a} :=
  (affineSections _).trans (Equiv.subtypeEquiv (Equiv.refl _) fun v => by
    simp [radical, sub_eq_zero])

end SHIGURE.Diagnostic.Numbering
