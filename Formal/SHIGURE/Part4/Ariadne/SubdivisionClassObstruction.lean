import Formal.SHIGURE.Part4.Ariadne.SubdivisionClassTwo
import Formal.SHIGURE.Part4.Ariadne.SubdivisionFramePaste
import Formal.SHIGURE.Part4.Ariadne.ClassifyObstruction

/-! # The specified class and repair existence in Theorem 11.12 -/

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

variable (H : Frame K R) (hf : L.P.Fixed H) (hc : H.Coherent)

/-- The actual closed defect in the new presentation projects to the
specified cycle of Theorem 11.5 with its original positive sign. -/
theorem project_cycle :
    F.faceCycle L ((layout e L).cycle (F.frame H)
      ((F.fixed_iff H L.P).mpr hf) ((F.coherent_iff H).mpr hc)) =
      L.cycle H hf hc :=
  Subtype.ext ((F.faceScope L).symm_apply_eq.mpr (F.relative_defect L H hf).symm)

/-- The degree-two identification preserves the specified class,
including when no repair exists. -/
theorem project_obstruction :
    F.twoEquiv L h S H ((layout e L).obstruction (scope e L h S) (F.frame H)
      ((F.fixed_iff H L.P).mpr hf) ((F.coherent_iff H).mpr hc)) =
      L.obstruction S H hf hc :=
  congrArg (L.class2 S H) (F.project_cycle L H hf hc)

include hf hc in
/-- The criterion of Theorem 11.5 gives the same answer on actual
lifts in each presentation and permission set. -/
theorem obstruction_repair :
    Nonempty (Repair (F.frame H) (layout e L) (scope e L h S)) ↔
      Nonempty (Repair H L S) := by
  rw [(layout e L).repair_iff _ _ ((F.fixed_iff H L.P).mpr hf)
    ((F.coherent_iff H).mpr hc), L.repair_iff H S hf hc,
    ← F.project_obstruction L h S H hf hc, map_eq_zero_iff _ (F.twoEquiv L h S H).injective]

end Factor

end SHIGURE.Ariadne.Subdivision
