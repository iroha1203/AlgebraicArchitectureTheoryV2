import Formal.SHIGURE.Part4.DeformationsObstructions.FirstOrderFiber
import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkCriterion
import Mathlib.RingTheory.Ideal.Over

/-!
# Localizing the chart at the very point used for its first-order lifts

## Implementation notes

The dimension theorem uses a quotient of a localization. The coordinate
ring in the first-order theorem is a quotient before localization. We
compare the two as algebras over the base field at the specified point.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint RingTheory Sequence
variable {k ι : Type*} [Field k] (x : ι → k) (I : Ideal (MvPolynomial ι k))
  (hx : I ≤ pointIdeal x)

/-- The evaluation kernel on the quotient defines a prime of the chart. -/
instance point_prime_quotient : (RingHom.ker (point x I hx)).IsPrime :=
  RingHom.ker_isPrime _

/-- Passing to the quotient sends the denominators at the point onto
the denominators at the corresponding point of the chart. -/
theorem denominators :
    (pointIdeal x).primeCompl.map (Ideal.Quotient.mk I) =
      (RingHom.ker (point x I hx)).primeCompl := by
  ext s
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective s
    exact ⟨p, h, rfl⟩

/-- The localized ambient quotient has the localization property for
the coordinate ring of the actual chart. -/
theorem chart_localization :
    IsLocalization.AtPrime (Chart x I) (RingHom.ker (point x I hx)) := by
  change IsLocalization (RingHom.ker (point x I hx)).primeCompl _
  rw [← denominators]
  exact IsLocalization.of_surjective (pointIdeal x).primeCompl (Ambient x)
    (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk (localIdeal x I)) Ideal.Quotient.mk_surjective rfl
    (by rw [Ideal.mk_ker, Ideal.mk_ker])

/-- Canonical comparison between the two orders of quotient and localization. -/
def chartEquiv : Chart x I ≃ₐ[k] Localization.AtPrime (RingHom.ker (point x I hx)) := by
  letI := chart_localization x I hx
  letI : IsScalarTower k (MvPolynomial ι k ⧸ I) (Chart x I) := by
    refine IsScalarTower.of_algebraMap_eq (R := k) (S := MvPolynomial ι k ⧸ I) (A := Chart x I) ?_
    intro a
    rw [IsScalarTower.algebraMap_apply k (Ambient x) (Chart x I),
      IsScalarTower.algebraMap_apply k (MvPolynomial ι k) (Ambient x)]
    rfl
  exact (IsLocalization.algEquiv (RingHom.ker (point x I hx)).primeCompl
    (Chart x I) (Localization.AtPrime (RingHom.ker (point x I hx)))).restrictScalars k

/-- The rank criterion in the local ring of the very chart whose lifts
are classified by the Jacobian kernel. -/
theorem smooth_at_iff [Fintype ι] {J : Type*} [Finite J] (f : J → MvPolynomial ι k)
    (hf : localIdeal x (Ideal.span (Set.range f)) = localIdeal x I)
    (rs : List (Ambient x)) (hr : IsRegular (Ambient x) rs)
    (hi : Ideal.ofList rs = localIdeal x I) :
    Algebra.FormallySmooth k (Localization.AtPrime (RingHom.ker (point x I hx))) ↔
      (jacobian x f).rank = rs.length := by
  rw [← smooth_iff x I f hx hf rs hr hi]
  exact ⟨fun _ => Algebra.FormallySmooth.of_equiv (chartEquiv x I hx).symm,
    fun _ => Algebra.FormallySmooth.of_equiv (chartEquiv x I hx)⟩

end SHIGURE.FirstOrder
