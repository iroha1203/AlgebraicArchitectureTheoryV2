import Formal.SHIGURE.Part4.Ariadne.CompareApplyChange
import Formal.SHIGURE.Part4.Ariadne.CompareRealArrows
import Formal.SHIGURE.Part4.Ariadne.TowerRepairRead
import Formal.SHIGURE.Part4.Ariadne.TowerNativeSame

/-! # Identifying the actual comparison of repairs with the cochain map -/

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

open Recovery HomologicalComplex
variable {T : Triple p q p' q' X Y} (L : Layout K) (S : Set L.Candidate)
  (h : Preserves T H H') (e : L.P.Fixed H) (e' : L.P.Fixed H')

/-- The image is the prescribed target defect in the native complex. -/
theorem Preserves.native_defect :
    (h.native L S).f 2 (actualDefect L S e) = actualDefect L S e' :=
  congrArg ULift.up (h.relative_defect e e')

/-- Theorem 11.22 acts on precisely the same operations and reidentifications
as the original functor of Construction 11.20. -/
theorem Preserves.native_square :
    h.repairs L S ⋙ readRepairs L S e' =
      readRepairs L S e ⋙ compareTo (h.native L S) _ _ (h.native_defect L S e e') := by
  apply Recovery.functor_ext
  · intro a
    simp only [Functor.comp_obj, compareTo_value]
    exact congrArg ULift.up (h.solve_edge L S a)
  · intro a b f
    simp only [Functor.comp_map, compareTo_label]
    rfl

include e e' in
/-- Sufficiency in Theorem 11.22 for actual repairs at the given scope. -/
theorem Preserves.native_equivalence (z : H.Coherent)
    (low : IsIso (homologyMap (h.native L S) 0) ∧ IsIso (homologyMap (h.native L S) 1) ∧
      Mono (homologyMap (h.native L S) 2)) :
    (h.repairs L S).IsEquivalence :=
  through_square _ _ _ (h.native_defect L S e e') _ _ _ (h.native_square L S e e')
    (read_equivalence L S e) (read_equivalence L S e') (actual_closed L S e z) low

end SHIGURE.Ariadne.TowerMap
