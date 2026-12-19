import Formal.SHIGURE.Part5.Transport.MarkedSquare
import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Algebra.Group.Subgroup.Map

/-!
# 定義15.7　比較と可換な自己同型と端点の中心化群

## Implementation notes

任意の比較とその両端への群準同型について、可換な正方形を作る元を部分群にまとめる。左右に同じ自己同型を作用させると、端点の冪等射の中心化群が得られる。
-/

open CategoryTheory CategoryTheory.Idempotents

universe v u
noncomputable section
namespace SHIGURE.Transport.Normalization
namespace Marked
variable {C : Type u} [Category.{v} C]

section
variable {H : Type*} [Group H] {X Y : C}
  (c : X ⟶ Y) (a : H →* Aut X) (b : H →* Aut Y)

/-- 定義15.7 の部分群を作る際の逆への閉性。比較を保つ二つの同型の逆も比較を保つ。 -/
theorem inv_square (x : Aut X) (y : Aut Y) (h : x.hom ≫ c = c ≫ y.hom) :
    x.inv ≫ c = c ≫ y.inv := by
  apply (cancel_epi x.hom).mp
  rw [Iso.hom_inv_id_assoc, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

/-- 定義15.7 の比較を保存する部分群。左右の作用は端点の自己同型への準同型で指定する。 -/
def preserving : Subgroup H where
  carrier := {g | (a g).hom ≫ c = c ≫ (b g).hom}
  one_mem' := by
    change (a 1).hom ≫ c = c ≫ (b 1).hom
    rw [map_one, map_one]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  mul_mem' := by
    intro x y hx hy
    change (a x).hom ≫ c = c ≫ (b x).hom at hx
    change (a y).hom ≫ c = c ≫ (b y).hom at hy
    change (a (x * y)).hom ≫ c = c ≫ (b (x * y)).hom
    rw [map_mul, map_mul]
    change ((a y).hom ≫ (a x).hom) ≫ c = c ≫ (b y).hom ≫ (b x).hom
    rw [Category.assoc, hx, ← Category.assoc, hy, Category.assoc]
  inv_mem' := by
    intro x hx
    change (a x⁻¹).hom ≫ c = c ≫ (b x⁻¹).hom
    rw [map_inv, map_inv]
    exact inv_square c (a x) (b x) hx

/-- 定義15.7 の適合性を与える正方形。 -/
theorem mem_preserving (g : H) : g ∈ preserving c a b ↔
    (a g).hom ≫ c = c ≫ (b g).hom := Iff.rfl

end

/-- 定義15.7 の端点の冪等射と可換な自己同型の群。 -/
def central (X : Marked C) : Subgroup (Aut X.point.X) :=
  preserving X.point.p (MonoidHom.id _) (MonoidHom.id _)

/-- 定義15.7 の中心化群の所属条件。 -/
theorem mem_central (X : Marked C) (a : Aut X.point.X) :
    a ∈ central X ↔ a.hom ≫ X.point.p = X.point.p ≫ a.hom := Iff.rfl

variable (P : Comparison C)

/-- 定義15.7 の端点の中心化群の直積 G。 -/
abbrev G := central P.left × central P.right

/-- 定義15.7 の像の両端での自己同型群の直積 Q。 -/
abbrev Q := Aut P.left.point × Aut P.right.point

/-- 定義15.7 の比較を保つ部分群 Γ。 -/
def compatible : Subgroup (G P) :=
  preserving P.hom.f ((central P.left).subtype.comp (MonoidHom.fst _ _))
    ((central P.right).subtype.comp (MonoidHom.snd _ _))

/-- 定義15.7 の正規化比較を保つ部分群 Δ。 -/
def observed : Subgroup (Q P) :=
  preserving ((normalize C).obj P).hom (MonoidHom.fst _ _) (MonoidHom.snd _ _)

/-- 定義15.7 の Γ の所属は元の比較の保存。 -/
theorem mem_compatible (g : G P) :
    g ∈ compatible P ↔ g.1.val.hom ≫ P.hom.f = P.hom.f ≫ g.2.val.hom := Iff.rfl

/-- 定義15.7 の Δ の所属は像の比較の保存。 -/
theorem mem_observed (q : Q P) :
    q ∈ observed P ↔ q.1.hom ≫ compress P.hom = compress P.hom ≫ q.2.hom := Iff.rfl

end Marked

end SHIGURE.Transport.Normalization
