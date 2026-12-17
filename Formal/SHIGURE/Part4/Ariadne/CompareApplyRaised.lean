import Formal.SHIGURE.Part4.Ariadne.CompareApplyChange
import Formal.SHIGURE.Part4.Ariadne.CompareRealArrows
import Formal.SHIGURE.Part4.Ariadne.CompareRealLift
import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead

/-! # The comparison square for actual repairs at different universes -/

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

open Recovery HomologicalComplex
variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (e : L.P.Fixed H) (e' : L.P.Fixed H')

universe l

/-- Read the actual operations in the common universe of the comparison. -/
def raisedRead : Repair H L S ⥤ Recovery.Object (enlarge.{_,l} (L.scopedComplex H S))
    (ULift.up (actualDefect L S e)) :=
  readRepairs L S e ⋙ liftFunctor _ _

/-- Raising universes and reading repairs preserve the full groupoid. -/
theorem raised_read_equivalence :
    (readRepairs L S e ⋙ liftFunctor.{_,l} _ _).IsEquivalence := by
  letI := read_equivalence L S e
  letI := lift_equivalence.{_,l} _ (actualDefect L S e)
  infer_instance

/-- The target defect is the image of the lifted source defect. -/
theorem Preserves.raised_defect :
    (h.raised L S).f 2 (ULift.up (actualDefect L S e)) = ULift.up (actualDefect L S e') :=
  congrArg ULift.up (congrArg ULift.up (h.relative_defect e e'))

/-- The comparison square keeps the two nested lifts on both cochains. -/
theorem Preserves.raised_square :
    h.repairs L S ⋙ raisedRead L S e' =
      raisedRead L S e ⋙ compareTo (h.raised L S) _ _ (h.raised_defect L S e e') := by
  apply Recovery.functor_ext
  · intro a
    simp only [Functor.comp_obj, compareTo_value]
    exact congrArg ULift.up (congrArg ULift.up (h.solve_edge L S a))
  · intro a b f
    simp only [Functor.comp_map, compareTo_label]
    rfl

include e e' in
/-- Sufficiency for two towers without requiring equal hom universes. -/
theorem Preserves.raised_equivalence (z : H.Coherent)
    (low : IsIso (homologyMap (h.raised L S) 0) ∧ IsIso (homologyMap (h.raised L S) 1) ∧
      Mono (homologyMap (h.raised L S) 2)) :
    (h.repairs L S).IsEquivalence :=
  through_square _ _ _ (h.raised_defect L S e e') _ _ _ (h.raised_square L S e e')
    (raised_read_equivalence L S e) (raised_read_equivalence L S e')
    (congrArg ULift.up (actual_closed L S e z)) low

end SHIGURE.Ariadne.TowerMap
