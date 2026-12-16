import Formal.SHIGURE.Part4.Ariadne.MayerExact
import Formal.SHIGURE.Part4.Ariadne.MayerExample

/-! # A cover and a failure of injectivity in (11.6) -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Mayer
universe u
variable {G : Type u} [CommGroup G]

/-- The complex on the face and the full complex yield the exact sequence. -/
theorem exact_cover (g : G) :
    (Mayer.sequence firstLoop boundary (Closed.whole cells) (frame g)).ShortExact :=
  Mayer.short_exact _ _ _ _ two_cover

/-- Repeating only the first loop destroys injectivity in degree one. -/
theorem inexact_repeat (g : G) (hg : g ≠ 1) :
    ¬ (Mayer.sequence firstLoop firstLoop firstLoop (frame g)).ShortExact := by
  intro hs
  have h : (atDegree firstLoop firstLoop firstLoop (frame g) 1).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hs 1
  have hi : Function.Injective ((Mayer.pair firstLoop firstLoop firstLoop (frame g)).f 1) :=
    (AddCommGrpCat.mono_iff_injective _).mp h.mono_f
  have he : corrected g = 0 := by
    apply hi
    apply (coordinates _ _ 1).injective
    rw [pair_apply, pair_apply, lost_on_first, map_zero]
  apply detected_on_face g hg
  rw [he, map_zero]

end SHIGURE.Ariadne.ReferenceExample
