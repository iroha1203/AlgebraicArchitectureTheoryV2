import Formal.SHIGURE.Part4.Ariadne.FiberTowerRead
import Formal.SHIGURE.Part4.Ariadne.CompareApplySquare

/-! # Reading the original comparison without a universe change -/

noncomputable section
namespace SHIGURE.Ariadne.TowerMap
open CategoryTheory Quiver
universe u v w t i j m n s r w' i' j' m' n'
variable {V : Type u} [Quiver.{v} V]
  {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
  {E' : Type w'} [Category.{t} E'] {B' : Type i'} [Category.{j'} B']
  {D' : Type m'} [Category.{n'} D'] {p' : E' ⥤ B'} {q' : B' ⥤ D'}
  {X : V → E} {Y : V → E'} {x y z : V}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X} {R' : Selection p' q' Y}
  {H : Frame K R} {H' : Frame K R'}

open Recovery ConstrainedChanges
variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (e : L.P.Fixed H) (e' : L.P.Fixed H')

/-- For the native cochain map one can read the fiber without an extra lift. -/
def Preserves.nativeReading :
    Reading (h.repairs L S) (h.native L S) (actualDefect L S e) :=
  reading _ _ _ (h.native_defect L S e e') _ _ _ (h.native_square L S e e')
    (read_bijective L S e)
    (read_equivalence L S e) (read_equivalence L S e')

/-- The source coordinates of this reading are those of Theorem 11.5. -/
theorem Preserves.native_source :
    (h.nativeReading L S e e').source = readRepairs L S e :=
  reading_source _ _ _ (h.native_defect L S e e') _ _ _ (h.native_square L S e e')
    (read_bijective L S e) (read_equivalence L S e) (read_equivalence L S e')

/-- The marked target is the prescribed operation, read in degree one. -/
theorem Preserves.native_target (k : Repair H' L S) :
    ((h.nativeReading L S e e').target.obj k).value = ULift.up k.solve.h :=
  reading_target _ _ _ (h.native_defect L S e e') _ _ _ (h.native_square L S e e')
    (read_bijective L S e) (read_equivalence L S e) (read_equivalence L S e') k

end SHIGURE.Ariadne.TowerMap
