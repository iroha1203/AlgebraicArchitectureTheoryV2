import Formal.SHIGURE.Part4.Ariadne.FiberTowerRead
import Formal.SHIGURE.Part4.Ariadne.CompareApplyRaised

/-! # The endpoint data of an actual comparison in Construction 11.20 -/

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

open Recovery ConstrainedChanges
variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (e : L.P.Fixed H) (e' : L.P.Fixed H')

universe l

/-- Larger universes preserve the bijection on actual objects. -/
theorem raised_read_bijective :
    Function.Bijective (readRepairs L S e ⋙ liftFunctor.{_,l} _ _).obj :=
  (liftedObjects.{_,l} _ (actualDefect L S e)).bijective.comp (read_bijective L S e)

/-- Theorem 11.21 applies to actual comparisons across hom universes. -/
def Preserves.raisedReading :
    Reading (h.repairs L S) (h.raised L S) (ULift.up (actualDefect L S e)) :=
  reading _ _ _ (h.raised_defect L S e e') _ _ _ (h.raised_square L S e e')
    (raised_read_bijective L S e)
    (raised_read_equivalence L S e) (raised_read_equivalence L S e')

/-- The whole source functor keeps both the edge and vertex cochains. -/
theorem Preserves.raised_source :
    (h.raisedReading L S e e').source = raisedRead L S e :=
  reading_source _ _ _ (h.raised_defect L S e e') _ _ _ (h.raised_square L S e e')
    (raised_read_bijective L S e)
    (raised_read_equivalence L S e) (raised_read_equivalence L S e')

/-- Read the specified correction without changing its value. -/
theorem Preserves.target_value (k : Repair H' L S) :
    ((h.raisedReading L S e e').target.obj k).value = ULift.up (ULift.up k.solve.h) :=
  reading_target _ _ _ (h.raised_defect L S e e') _ _ _ (h.raised_square L S e e')
    (raised_read_bijective L S e)
    (raised_read_equivalence L S e) (raised_read_equivalence L S e') k

/-- The first coordinate of the cone witness is the actual target reidentification. -/
theorem Preserves.target_label (k : Repair H' L S) (x : EndpointFiber (h.repairs L S) k) :
    (((h.raisedReading L S e e').transfer k).obj x).iso.hom.label =
      ULift.up (ULift.up x.iso.hom.translate.b) :=
  ((h.raisedReading L S e e').identification k x).trans
    (reading_label _ _ _ (h.raised_defect L S e e') _ _ _ (h.raised_square L S e e')
      (raised_read_bijective L S e)
      (raised_read_equivalence L S e) (raised_read_equivalence L S e') x.iso.hom)

end SHIGURE.Ariadne.TowerMap
