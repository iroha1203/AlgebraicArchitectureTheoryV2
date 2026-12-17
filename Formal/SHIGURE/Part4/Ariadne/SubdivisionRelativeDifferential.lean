import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeFaces
import Formal.SHIGURE.Part4.Ariadne.SubdivisionRelativeEdges
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordDifferential
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFrameFixed

/-! # The relative face equation in Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (S : Set L.Candidate)

/-- The new relative equation uses just the old edge component
of the coordinate change, in every permission set. -/
theorem relative_d1 (a : (layout e L).C1 F.selection (scope e L h S)) :
    (layout e L).d1 F.selection (scope e L h S) a =
      F.faceScope L (L.d1 R S (F.edgeScope L h S a).1) :=
  Subtype.ext (F.collapse_d1 K a.val)

/-- The specified relative defect is preserved by the very same
face identification. No coherence is needed for this cochain equality. -/
theorem relative_defect (H : Frame K R) (hf : L.P.Fixed H) :
    F.faceScope L (L.P.defect H hf) =
      (layout e L).P.defect (F.frame H) ((F.fixed_iff H L.P).mpr hf) :=
  Subtype.ext (F.face_delta H)

end Factor

end SHIGURE.Ariadne.Subdivision
