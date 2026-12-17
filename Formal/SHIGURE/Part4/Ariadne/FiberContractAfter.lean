import Formal.SHIGURE.Part4.Ariadne.FiberContractData
import Formal.SHIGURE.Part4.Ariadne.TowerContractCompare
import Formal.SHIGURE.Part4.Ariadne.CompareApplyRaised

/-! # The comparison square after contraction and change of tower -/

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

open Recovery Subdivision HomologicalComplex
variable {T : Triple p q p' q' X Y} {e : Edge V}
  (F : Subdivision.Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)
  (g : Preserves T H H') (a : L.P.Fixed H) (a' : L.P.Fixed H')

/-- Contracting and then comparing preserves the original target defect. -/
theorem Preserves.after_defect :
    ((g.after F L h S).raised).f 2
      (ULift.up (actualDefect (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a))) =
      ULift.up (actualDefect L S a') := by
  change (g.raised L S).f 2 (ULift.up ((F.contraction L h S H).f 2
    (actualDefect (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a)))) = _
  rw [F.contract_defect L h S H a]
  exact g.raised_defect L S a a'

/-- The composite uses the projection in degrees zero and one followed
by the kernel maps of the upper functor. -/
theorem Preserves.after_square :
    g.afterRepairs F L h S ⋙ raisedRead L S a' =
      raisedRead (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a) ⋙
        compareTo (g.after F L h S).raised _ _ (g.after_defect F L h S a a') := by
  apply Recovery.functor_ext
  · intro x
    simp only [Functor.comp_obj, compareTo_value]
    exact congrArg ULift.up (congrArg ULift.up (g.after_one F L h S x).symm)
  · intro x y f
    simp only [Functor.comp_map, compareTo_label]
    rfl

end SHIGURE.Ariadne.TowerMap
