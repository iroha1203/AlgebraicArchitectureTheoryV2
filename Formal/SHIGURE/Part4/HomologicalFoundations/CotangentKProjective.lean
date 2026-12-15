import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentStage
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory.KProjective

/-!
# The K-projective cotangent complex (C.1)

For a commutative k-algebra A, the normalized polynomial resolution gives
a complex of projective A-modules after taking differentials over k and
base change to A.

## Implementation notes

Extension along `embeddingDownNat` realizes the grading of C.1 and provides
the support instance used by mathlib's K-projectivity criterion. Defining
the differential separately on integer indices would duplicate this construction.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- The full cotangent complex of C.1 in cohomological grading, extended by zero
above degree zero for use with the Hom complex. -/
abbrev cochain : CochainComplex (ModuleCat.{u} A) ℤ :=
  (full A).extend ComplexShape.embeddingDownNat

/-- Identify degree −n of `cochain` with the normalized term in simplicial degree n. -/
def cochainXIso (n : ℕ) : (cochain A).X (-(n : ℤ)) ≅ (full A).X n :=
  (full A).extendXIso ComplexShape.embeddingDownNat (i := n) rfl

/-- Under `cochainXIso`, the differential is the original Moore differential of C.1. -/
theorem cochain_d (m n : ℕ) :
    (cochain A).d (-(m : ℤ)) (-(n : ℤ)) =
      (cochainXIso A m).hom ≫ (full A).d m n ≫ (cochainXIso A n).inv :=
  (full A).extend_d_eq ComplexShape.embeddingDownNat (i := m) (j := n) rfl rfl

/-- The positive degrees of `cochain` vanish by extension from the simplicial grading. -/
theorem cochain_isZero_of_pos (i : ℤ) (hi : 0 < i) : IsZero ((cochain A).X i) :=
  (cochain A).isZero_of_isStrictlyLE 0 i hi

/-- In C.1, the splitting of normalization gives projectivity in every nonpositive
degree of `cochain`, and the remaining terms are zero. -/
theorem cochain_projective (i : ℤ) : Projective ((cochain A).X i) := by
  by_cases hi : 0 < i
  · exact (cochain_isZero_of_pos A i hi).projective
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨(-i).toNat, by omega⟩
  exact Projective.of_iso (cochainXIso A n).symm (full_projective A n)

/-- The bounded-above projective model of C.1 is K-projective, as required to
compute derived Hom out of the full cotangent complex. -/
theorem cochain_isKProjective : (cochain A).IsKProjective := by
  letI : ∀ i : ℤ, Projective ((cochain A).X i) := cochain_projective A
  exact CochainComplex.isKProjective_of_projective (cochain A) 0

end SHIGURE.Cotangent
