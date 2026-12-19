import Formal.SHIGURE.Part5.Diagnostics.CopyCoker
import Formal.SHIGURE.Part5.Diagnostics.CopySplit
import Formal.SHIGURE.Part5.Diagnostics.CopyLow

/-!
# 例16.23　面複製の直和分解と全比較

## Implementation notes

全体の面に Option を使うと、新面があるという仮定を自動的に満たす。面の差が第二成分の基底になるため、三辺の像を変えずに余核の符号を固定できる。
-/

open CategoryTheory HomologicalComplex Finsupp
universe u v r
noncomputable section
namespace SHIGURE.Diagnostic.Duplicate
open Deformation
variable {K : Cells.{u}} {X : Type u} [Finite X] {T : Type v}

variable (K : Cells.{u}) (g : K.F) (Λ : Type r) [CommRing Λ]

/-- 例16.23 の旧面から一枚だけ複製する名前の射影。 -/
def forgetCopy (K : Cells.{u}) (g : K.F) (a : Option K.F) := a.getD g

/-- 例16.23 の収縮は複製した面を指定した面に送る。 -/
theorem forgetCopy_none : forgetCopy K g none = g := rfl

/-- 例16.23 の収縮は旧名を保つ。 -/
theorem forgetCopy_left : Function.LeftInverse (forgetCopy K g) some := fun _ => rfl

/-- 例16.23 の新名は旧名のどれとも異なる。 -/
theorem fresh : (none : Option K.F) ∉ Set.range some := by
  rintro ⟨a,h⟩
  cases h

/-- 例16.23 の面は旧名かただ一つの新名のどちらか。 -/
theorem names (y : Option K.F) : y = none ∨ y ∈ Set.range some := by
  cases y with
  | none => exact .inl rfl
  | some a => exact .inr ⟨a,rfl⟩

/-- 例16.23 の複製の収縮 r。 -/
def retract : Chain (cells K g) K Λ := collapse K (forgetCopy K g) Λ

/-- 例16.23 の収縮は次数 0,1 では恒等で、面の名前だけを戻す。 -/
theorem retract_eq :
    (retract K g Λ).v = LinearMap.id ∧ (retract K g Λ).e = LinearMap.id ∧
    (∀ x, (retract K g Λ).f (single x 1) = single (forgetCopy K g x) 1) :=
  ⟨rfl,rfl,fun x => collapse_single _ _ x 1⟩

/-- 例16.23 の二次鎖での直和分解。低次数には恒等を使う。 -/
def fullSplit : ((cells K g).F →₀ Λ) ≃ₗ[Λ] (K.F →₀ Λ) × Λ :=
  split K (forgetCopy K g) some none (forgetCopy_left K g) (fresh K) (names K) Λ

/-- 例16.23 の直和分解で r は第一射影であり、第二成分は新面の係数。 -/
theorem fullSplit_apply (z : (cells K g).F →₀ Λ) :
    fullSplit K g Λ z = ((retract K g Λ).f z,z none) := rfl

/-- 例16.23 の直和分解で第二成分の基底は二面の差。 -/
theorem fullSplit_new :
    (fullSplit K g Λ).symm (0,1) = single none 1 - single (some g) 1 :=
  split_symm_zero_one K (forgetCopy K g) some none (forgetCopy_left K g) (fresh K) (names K) Λ

/-- 例16.23 の直和では第二成分に依らず第一成分だけが微分に寄与する。 -/
theorem fullSplit_boundary (z : K.F →₀ Λ) (c : Λ) :
    (cells K g).boundary2 Λ ((fullSplit K g Λ).symm (z,c)) = K.boundary2 Λ z :=
  boundary2_split_symm K (forgetCopy K g) some none (forgetCopy_left K g) (fresh K)
    (names K) Λ z c

/-- 例16.23 の零次・一次では収縮の双対が同型を誘導する。 -/
theorem low (n : ℤ) (hn : n = 0 ∨ n = 1) :
    Function.Bijective (homologyMap (retract K g Λ).pull n).hom :=
  low_bijective K _ (forgetCopy_left K g).surjective Λ n hn

/-- 例16.23 の二次では収縮の双対が単射を誘導する。 -/
theorem high :
    Function.Injective (homologyMap (retract K g Λ).pull 2).hom :=
  compare_injective K Λ _ (forgetCopy_left K g).surjective

/-- 例16.23 の二次比較の余核。 -/
def fullCoker :
    (((cells K g).cochains Λ).homology 2 ⧸
      LinearMap.range (homologyMap (retract K g Λ).pull 2).hom) ≃ₗ[Λ] Λ :=
  coker K Λ (forgetCopy K g) some none (forgetCopy_left K g) (fresh K) (names K)

/-- 例16.23 の余核の座標は新しい面の値から旧面の値を引いたもの。 -/
theorem fullCoker_top (z : (cells K g).F → Λ) :
    fullCoker K g Λ (Submodule.Quotient.mk (topClass (cells K g) Λ z)) =
      z none - z (some g) :=
  coker_top K Λ (forgetCopy K g) some none (forgetCopy_left K g) (fresh K) (names K) z

end SHIGURE.Diagnostic.Duplicate
