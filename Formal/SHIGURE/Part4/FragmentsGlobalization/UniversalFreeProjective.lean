import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalDegrees
import Formal.SHIGURE.Part4.FragmentsGlobalization.UniversalProjective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! # Projectivity of the free model used in the derived pullback

Proposition 13.7(4). The two free terms give degreewise projectivity. The support bound
then gives K-projectivity without any finiteness of the bases.

## Implementation notes

Use the K-projective comparison between the full standard construction
and the free model. Tensoring an arbitrary quasi-isomorphism with the
integers over A would require an additional justification.
-/

noncomputable section
namespace SHIGURE.Universal
universe u v w t r z
open Algebra CategoryTheory CategoryTheory.Limits Dyadic
variable (R : Type u) [CommRing R]

/-- The specified generators really are a basis over the current coefficient ring. -/
def freeBasis : Module.Basis ℕ R (F R) :=
  Module.Basis.ofRepr (LinearEquiv.refl R (F R))

/-- The basis retains each specified generator. -/
theorem freeBasis_apply (n : ℕ) : freeBasis R n = e R n := rfl

/-- Projectivity in all cohomological degrees, including both free terms. -/
theorem K_projective (i : ℤ) : Projective ((K R).X i) := by
  have h : Projective (ModuleCat.of R (F R)) := ModuleCat.projective_of_free (freeBasis R)
  by_cases p : i = -1
  · subst i
    exact Projective.of_iso (relationsIso R).symm h
  by_cases q : i = 0
  · subst i
    exact Projective.of_iso (changesIso R).symm h
  exact (K_zero R i p q).projective

/-- Projectivity and boundedness justify using this complex for derived operations. -/
theorem K_model : CochainComplex.IsKProjective (K R) := by
  letI := K_projective R
  exact CochainComplex.isKProjective_of_projective _ 0

end SHIGURE.Universal
