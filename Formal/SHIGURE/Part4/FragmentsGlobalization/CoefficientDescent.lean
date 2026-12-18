import Formal.SHIGURE.Part4.FragmentsGlobalization.CoefficientRepresentative
import Formal.SHIGURE.Part4.FragmentsGlobalization.BinaryCohomology
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceCechResult

/-! # The connecting morphism on the Čech quotient

## Implementation notes

Transport along (13.6) first and prove agreement with the canonical
connecting morphism on all representatives. This avoids choosing
a section of the quotient and proves independence of both lifts.
-/

noncomputable section
namespace SHIGURE.Coefficient
universe u v w t r z
open CategoryTheory HomologicalComplex Exhaustion Protocol
open Alternating

open Protocol.Prefix

/-- The Čech quotient maps to the original cohomology group. -/
def descend : Alternating.Quot →+ globalComplex.homology 1 :=
  Binary.cohomology.symm.toAddEquiv.toAddMonoidHom.comp Binary.inclusion

/-- The formula uses the connecting morphism of the actual short exact
sequence on every overlap representative. -/
theorem descend_apply (g : Alternating.Group (away 6)) :
    descend (Alternating.project (g.val 0)) = connecting (overlap g) := by
  obtain ⟨x,a,h,e⟩ := lift g
  rw [value g x a h e]
  change Binary.cohomology.symm (Binary.inclusion _) = classMap a
  apply Binary.cohomology.injective
  rw [LinearEquiv.apply_symm_apply,Binary.cohomology_apply]
  exact Binary.inclusion_apply (represents g x a h e)

/-- Every possible initial value occurs, so the formula determines the map. -/
theorem unique (f : Alternating.Quot →+ globalComplex.homology 1)
    (hf : ∀ g : Alternating.Group (away 6),
      f (Alternating.project (g.val 0)) = connecting (overlap g)) : f = descend := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨q,rfl⟩ := QuotientAddGroup.mk'_surjective changes x
  obtain ⟨g,rfl⟩ := six.surjective q
  exact (hf g).trans (descend_apply g).symm

/-- This connecting map loses no Čech class. -/
theorem injective : Function.Injective descend :=
  Binary.cohomology.symm.injective.comp Binary.injective

end SHIGURE.Coefficient
