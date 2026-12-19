import Formal.SHIGURE.Part5.Arithmetic.PrimitiveBase

/-!
# 定理16.29　構成11.20 の全データを保つ比較との一致

## Implementation notes

辺輸送から作った比較を、二つの塔の指定データを保つ構成11.20 に適用する。整数比較への移行と実際の操作の読み取りの双方に使えるよう、宇宙の持ち上げを行う前の全成分で一致を示す。
-/

open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
noncomputable section
namespace SHIGURE.Ariadne.Integral
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}
  {T : TowerMap.Triple p q p' q' X Y}
open TowerMap
variable (L : Layout K) (S : Set L.Candidate) (u : Preserves T H H')

/-- 定理16.29 の比較と構成11.20 の比較は全次数で同じ核写像を使う。 -/
theorem induced_app (n : ℕ) :
    (induced (phi T R R') (base_edge u.base) L S H H').app n =
      (u.comparison L S).app n := by
  match n with
  | 0 | 1 | 2 | 3 | _+4 => rfl

/-- 定理16.29 を構成11.20 に適用すると指定された比較そのものになる。 -/
theorem induced_eq :
    induced (phi T R R') (base_edge u.base) L S H H' = u.comparison L S := by
  have h := funext (induced_app L S u)
  generalize induced (phi T R R') (base_edge u.base) L S H H' = a at h ⊢
  generalize u.comparison L S = b at h ⊢
  cases a
  cases b
  cases h
  rfl

end SHIGURE.Ariadne.Integral
