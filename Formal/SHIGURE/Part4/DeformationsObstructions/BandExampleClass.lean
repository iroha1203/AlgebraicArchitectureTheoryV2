import Formal.SHIGURE.Part4.DeformationsObstructions.BandTripleExample
import Formal.SHIGURE.Part4.DeformationsObstructions.BandExampleEffective
import Formal.SHIGURE.Part4.DeformationsObstructions.BandGlobal

/-! # A nonzero representative which can be corrected -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

namespace Test

/-- The identity transitions admit a realization. -/
theorem realized_zero : Realized (constant 0) :=
  effective _ coherent_zero

/-- Giving a unit to every ordered pair does not itself come from identifications. -/
theorem unrealized : ¬Realized (constant 1) := fun h => incoherent_one h.coherent

/-- Nevertheless the very same family becomes realizable after correction. -/
theorem vanishes : (constant 1).obstruction standard (compatible 1) = 0 :=
  ((constant 1).identified_iff standard (compatible 1) effective).mpr
    ⟨(),⟨based (constant 0)⟩⟩

/-- Some correction is nonzero, since the original family is not realizable. -/
theorem changed : ∃ a : Cochains coeff 1,
    Realized ((constant 1).adjust standard a) ∧ (constant 1).adjust standard a ≠ constant 1 := by
  obtain ⟨a,ha⟩ := ((constant 1).global_iff standard (compatible 1) effective).mp vanishes
  exact ⟨a,ha,fun eq => unrealized (eq ▸ ha)⟩

end Test

end SHIGURE.Banded
