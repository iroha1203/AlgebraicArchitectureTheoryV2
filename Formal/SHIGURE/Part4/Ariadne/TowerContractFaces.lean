import Formal.SHIGURE.Part4.Ariadne.TowerContractData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameFixed

/-! # Face and triple coordinates of contraction in Construction 11.20 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision.Factor
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate) (H : Frame K R)

/-- The old face cochain is read on precisely the corresponding faces. -/
theorem contraction_two (c : (layout e L).C2 F.selection) :
    ((F.contraction L h S H).f 2 (ULift.up c)).down = (F.faceScope L).symm c := rfl

/-- Three-cells are identified in the same direction. -/
theorem contraction_three (d : (layout e L).C3 F.selection) :
    ((F.contraction L h S H).f 3 (ULift.up d)).down = (F.tripleScope L).symm d := rfl

/-- The actual relative defect is sent to the original relative defect. -/
theorem contraction_defect (a : L.P.Fixed H) :
    ((F.contraction L h S H).f 2 (ULift.up
      ((layout e L).P.defect (F.frame H) ((F.fixed_iff H L.P).mpr a)))).down =
      L.P.defect H a := by
  rw [F.contraction_two]
  apply (F.faceScope L).symm_apply_eq.mpr
  exact Subtype.ext (F.face_delta H).symm

end SHIGURE.Ariadne.Subdivision.Factor
