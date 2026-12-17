import Formal.SHIGURE.Part4.Ariadne.TowerContractFaces
import Formal.SHIGURE.Part4.Ariadne.TowerContractAction
import Formal.SHIGURE.Part4.Ariadne.FiberTowerRead
import Formal.SHIGURE.Part4.Ariadne.CompareRealArrows
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFramePaste

/-! # The actual contraction square for Theorems 11.21 and 11.22 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Factor
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

open Recovery HomologicalComplex
variable (a : L.P.Fixed H)

/-- At the cochain level contraction preserves the specified defect. -/
theorem contract_defect :
    (F.contraction L h S H).f 2 (actualDefect (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a)) = actualDefect L S a :=
  congrArg ULift.up (F.contraction_defect L h S H a)

/-- The comparison on the actual repair groupoids is contraction in
degree one on objects and degree zero on reidentifications. -/
theorem contract_read_square :
    F.shrink L h S H ⋙ readRepairs L S a =
      readRepairs (layout e L) (scope e L h S) ((F.fixed_iff H L.P).mpr a) ⋙ compareTo (F.contraction L h S H) _ _
        (F.contract_defect L h S H a) := by
  apply Recovery.functor_ext
  · intro x
    simp only [Functor.comp_obj, compareTo_value]
    exact congrArg ULift.up (F.contraction_repair L h S H x).symm
  · intro x y f
    simp only [Functor.comp_map, compareTo_label]
    rfl

end SHIGURE.Ariadne.Subdivision.Factor
