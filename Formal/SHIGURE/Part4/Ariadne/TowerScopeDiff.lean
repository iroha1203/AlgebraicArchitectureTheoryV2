import Formal.SHIGURE.Part4.Ariadne.TowerScopeData

/-! # Compatibility with the relative differentials and enlarging the permission set -/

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

variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)

/-- The restricted square at vertices. -/
theorem Preserves.scoped_d0 (h : Preserves T H H') (b : L.C0 R S) :
    scoped1 L S T R R' (L.d0 R S b) = L.d0 R' S (h.scoped0 L S b) :=
  Subtype.ext (h.d0 b.val)

/-- The restricted square at edges. -/
theorem Preserves.scoped_d1 (h : Preserves T H H') (a : L.C1 R S) :
    fixed2 T R R' L.P (L.d1 R S a) = L.d1 R' S (scoped1 L S T R R' a) :=
  Subtype.ext (h.d1 a.val)

/-- The restricted square at faces is independent of the scope. -/
theorem Preserves.scoped_d2 (h : Preserves T H H') (d : L.C2 R) :
    fixed3 T R R' L.P (L.d2 R d) = L.d2 R' (fixed2 T R R' L.P d) :=
  Subtype.ext (h.d2 d.val)

variable {S} {S' : Set L.Candidate}

/-- Scope enlargement commutes with the vertex comparison. -/
theorem Preserves.inc0 (h : Preserves T H H') (u : S ⊆ S') (b : L.C0 R S) :
    h.scoped0 L S' (L.inc0 R u b) = L.inc0 R' u (h.scoped0 L S b) := rfl

/-- Scope enlargement commutes with the edge comparison. -/
theorem inc1 (T : Triple p q p' q' X Y) (R' : Selection p' q' Y)
    (u : S ⊆ S') (a : L.C1 R S) :
    scoped1 L S' T R R' (L.inc1 R u a) = L.inc1 R' u (scoped1 L S T R R' a) := rfl

end SHIGURE.Ariadne.TowerMap
