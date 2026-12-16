import Formal.SHIGURE.Part4.Ariadne.MayerData
import Formal.SHIGURE.Part4.Ariadne.SectionsTest

/-! # Why the cover matters in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory Limits CellExample Mayer
universe u
variable {G : Type u} [CommGroup G]

/-- The face together with the full presentation covers all four degrees. -/
theorem two_cover : Closed.Covers (pieces boundary (Closed.whole cells)) :=
  CellExample.covers.2

/-- Two copies of the first loop still omit the second one. -/
theorem two_miss : ¬ Closed.Covers (pieces firstLoop firstLoop) := by
  intro h
  obtain ⟨b, hb⟩ := h.edges ⟨vertex, vertex, true⟩
  cases b <;> exact Bool.false_ne_true (Eq.symm hb)

/-- The relative correction as an element of the native group in degree one. -/
def corrected (g : G) : (firstLoop.relative (frame g)).X 1 :=
  ULift.up (⟨rightOnly g, discarded g⟩ : firstLoop.rel1 (selection G))

/-- With the full presentation retained, the correction is detected on the first piece. -/
theorem detected_on_face (g : G) (hg : g ≠ 1) :
    ((Mayer.pair firstLoop boundary (Closed.whole cells) (frame g) ≫ biprod.fst).f 1)
      (corrected g) ≠ 0 := by
  rw [Mayer.pair, biprod.lift_fst]
  intro e
  exact onFace_ne g hg (congrArg ULift.down e)

/-- On the repeated piece the nonzero correction disappears. -/
theorem lost_on_first (g : G) :
    ((LocalKernel.toPiece firstLoop firstLoop (frame g)).f 1) (corrected g) = 0 :=
  congrArg ULift.up (Subtype.ext (discarded g))

end SHIGURE.Ariadne.ReferenceExample
