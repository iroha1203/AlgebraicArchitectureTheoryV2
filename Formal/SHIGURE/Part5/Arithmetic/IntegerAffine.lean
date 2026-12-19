import Formal.SHIGURE.Part4.Ariadne.ReferenceTransport
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Ring.AddAut

/-!
# 例16.30　整数アフィン群と圏の塔

## Implementation notes

整数の平行移動を保つため、線形成分の単数群と整数加法群の半直積を使う。一対象圏の積は通常の写像合成と同じ順なので、経路での記述順を反転して積に移す。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Ariadne.IntegerAffine

/-- 例16.30 の符号による加法群への作用。 -/
def signAction : ℤˣ →* MulAut (Multiplicative ℤ) :=
  (MulAutMultiplicative ℤ).symm.toMonoidHom.comp AddAut.mulLeft

/-- 例16.30 の整数アフィン群。 -/
abbrev Aff := SemidirectProduct (Multiplicative ℤ) ℤˣ signAction

/-- 例16.30 の平行移動量と線形成分で与えた元。 -/
def affine (t : ℤ) (s : ℤˣ) : Aff := ⟨Multiplicative.ofAdd t, s⟩

/-- 例16.30 の合成での平行移動量。 -/
theorem affine_mul (t u : ℤ) (s r : ℤˣ) :
    affine t s * affine u r = affine (t + (s : ℤ) * u) (s * r) := rfl

/-- 例16.30 の線形成分への射影。 -/
def linear : SingleObj Aff ⥤ SingleObj ℤˣ :=
  SingleObj.mapHom _ _ SemidirectProduct.rightHom

/-- 例16.30 の一点への射影。 -/
def terminal : SingleObj ℤˣ ⥤ Discrete Unit := (Functor.const _).obj ⟨()⟩

/-- 例16.30 の唯一の頂点。 -/
abbrev point := SingleObj.star Aff

/-- 例16.30 の射影の作用。 -/
theorem linear_map (t : ℤ) (s : ℤˣ) :
    linear.map (show point ⟶ point from affine t s) = s := rfl

/-- 例16.30 の強い opcartesian 性は全ての射が同型であることから従う。 -/
theorem strong (g : point ⟶ point) : Strong linear g := Strong.iso linear (asIso g)

/-- 例16.30 では下の圏への合成に関しても全ての射が強い opcartesian 射。 -/
theorem strong_total (g : point ⟶ point) : Strong (linear ⋙ terminal) g :=
  Strong.iso _ (asIso g)

/-- 例16.30 の整数平行移動は射影の縦自己同型。 -/
def translate (t : ℤ) : Vertical linear point :=
  ⟨asIso (show point ⟶ point from affine t 1), Aut.ext rfl⟩

/-- 例16.30 の平行移動の作用素。 -/
theorem arrow_translate (t : ℤ) : arrow (translate t) = affine t 1 := rfl

/-- 例16.30 の固定ループ r は射影の核に入り、反転 a は入らない。 -/
theorem projection_test :
    linear.map (show point ⟶ point from affine 1 1) = 𝟙 _ ∧
    linear.map (show point ⟶ point from affine 0 (-1)) ≠ 𝟙 _ := by
  refine ⟨rfl, ?_⟩
  change (-1 : ℤˣ) ≠ 1
  decide

end SHIGURE.Ariadne.IntegerAffine
