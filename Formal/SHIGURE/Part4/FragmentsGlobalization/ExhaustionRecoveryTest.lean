import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStageTest
import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionIntegerTower

/-! # Recovery and loss of a coordinate in Construction 13.4 -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Ariadne Ariadne.CellExample Ariadne.ReferenceExample

namespace Test

/-- All degrees, including degree zero, still recover the original
relative cochains on the increasing loop presentation. -/
theorem loop_recovers {G : Type*} [CommGroup G] (g : G) (b : ℤ) :
    Recovers ((original firstLoop (frame g)).X b)
      (fun a => (piece loopCover firstLoop (frame g) a).X b)
      (fun a => (transition loopCover firstLoop (frame g) a).f b)
      (fun a => (project loopCover firstLoop (frame g) a).f b) :=
  original_recovers _ _ _ _

/-- All stages below degree zero carry just the zero element. -/
theorem below {G : Type*} [CommGroup G] (g : G) (a : ℕ) :
    Subsingleton ((piece loopCover firstLoop (frame g) a).X (-1)) := by
  apply absent
  exact (ComplexShape.notMem_range_embeddingUpIntGE_iff _ _).mpr (by decide)

/-- Retaining no information about one free integer variable at any
stage destroys uniqueness even for surjective transition maps. -/
theorem hidden :
    ¬ Recovers ℤ (fun _ => Unit) (fun _ => id) (fun _ _ => ()) := by
  intro h
  have k := h (fun _ => ()) (fun _ => rfl)
  exact Int.zero_ne_one (k.unique (y₁ := 0) (y₂ := 1) (fun _ => rfl) (fun _ => rfl))

end Test

end SHIGURE.Exhaustion
