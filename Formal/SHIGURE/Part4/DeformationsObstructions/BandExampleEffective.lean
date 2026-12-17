import Formal.SHIGURE.Part4.DeformationsObstructions.BandTrivialize
import Formal.SHIGURE.Part4.DeformationsObstructions.BandEffective
import Formal.SHIGURE.Part4.DeformationsObstructions.BandAll

/-! # Effective descent in the integer groupoid -/

noncomputable section
namespace SHIGURE.Banded
open Cech CategoryTheory
universe u v w t r z
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}

namespace Test

/-- The comparison from zero realizes any coherent family, including
families involving nontrivial automorphisms. -/
theorem effective : Effective diagram := by
  intro g hg
  refine ⟨(),based g,?_⟩
  funext s
  rw [Identification.induced_apply,based_read,based_read,← g.entry_pair s,
    ← g.entry_swap]
  exact hg.entry_comp _ _ _

end Test

end SHIGURE.Banded
