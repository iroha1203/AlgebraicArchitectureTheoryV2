import Formal.SHIGURE.Part4.Ariadne.TowerPathTransport

/-! # The four cell maps of Construction 11.20 -/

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
  {K : Cells.{u,v,s,r} V}

variable (T : Triple p q p' q' X Y) (R : Selection p q X) (R' : Selection p' q' Y)

/-- Apply the kernel map at the vertex. -/
def map0 : R.C0 →+ R'.C0 where
  toFun b x := phi T R R' x (b x)
  map_zero' := by funext x; exact map_zero _
  map_add' a b := by funext x; exact map_add _ _ _

/-- Apply the kernel map at the edge target. -/
def map1 : R.C1 →+ R'.C1 where
  toFun b x := phi T R R' x.2.1 (b x)
  map_zero' := by funext x; exact map_zero _
  map_add' a b := by funext x; exact map_add _ _ _

/-- Apply the kernel map at the face target. -/
def map2 (K : Cells V) : R.C2 K →+ R'.C2 K where
  toFun b x := phi T R R' (K.tgt x) (b x)
  map_zero' := by funext x; exact map_zero _
  map_add' a b := by funext x; exact map_add _ _ _

/-- Apply the kernel map at the three-cell target. -/
def map3 (K : Cells V) : R.C3 K →+ R'.C3 K where
  toFun b x := phi T R R' (K.finish x) (b x)
  map_zero' := by funext x; exact map_zero _
  map_add' a b := by funext x; exact map_add _ _ _

variable {T R R'} {H : Frame K R} {H' : Frame K R'}

/-- Equality of the full defect cochains. -/
theorem Preserves.defect (h : Preserves T H H') :
    map2 T R R' K H.delta = H'.delta := funext h.delta

end SHIGURE.Ariadne.TowerMap
