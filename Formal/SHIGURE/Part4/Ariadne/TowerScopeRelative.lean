import Formal.SHIGURE.Part4.Ariadne.TowerScopeFixed

/-! # The three relative squares for arbitrary closed fixed parts -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' t' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t'} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

variable {T : Triple p q p' q' X Y} (P : Closed K)

/-- The ambient comparison respects the relative differential in degree 0. -/
theorem Preserves.relative_d0 (h : Preserves T H H') (a : P.rel0 R) :
    fixed1 T R R' P (P.rd0 R a) = P.rd0 R' (fixed0 T R R' P a) :=
  Subtype.ext (h.d0 a.val)

/-- The ambient comparison respects the relative differential in degree 1. -/
theorem Preserves.relative_d1 (h : Preserves T H H') (a : P.rel1 R) :
    fixed2 T R R' P (P.rd1 R a) = P.rd1 R' (fixed1 T R R' P a) :=
  Subtype.ext (h.d1 a.val)

/-- The ambient comparison respects the relative differential in degree 2. -/
theorem Preserves.relative_d2 (h : Preserves T H H') (a : P.rel2 R) :
    fixed3 T R R' P (P.rd2 R a) = P.rd2 R' (fixed2 T R R' P a) :=
  Subtype.ext (h.d2 a.val)

end SHIGURE.Ariadne.TowerMap
