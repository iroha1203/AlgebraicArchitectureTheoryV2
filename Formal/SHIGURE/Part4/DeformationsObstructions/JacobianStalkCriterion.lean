import Formal.SHIGURE.Part4.DeformationsObstructions.JacobianStalkDimension
import Formal.SHIGURE.Part4.HomologicalFoundations.RationalQuotient

/-!
# Jacobian criterion for a local complete intersection (Theorem 12.4)

The regular sequence and the family used to compute the Jacobian may
be different. In particular adding a redundant Law does not change
the number on the right hand side of the criterion.
-/

noncomputable section
namespace SHIGURE.FirstOrder
open MvPolynomial RationalPoint IsLocalRing RingTheory Sequence
variable {k ι J : Type*} [Field k] (x : ι → k) (I : Ideal (MvPolynomial ι k))

/-- The stalk obtained by first localizing the ambient affine space. -/
abbrev Chart := Ambient x ⧸ localIdeal x I

/-- The prescribed point ensures that the stalk is nonzero. -/
theorem chart_nontrivial (hx : I ≤ pointIdeal x) : Nontrivial (Chart x I) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  apply ne_top_of_le_ne_top (maximalIdeal.isMaximal (Ambient x)).ne_top
  rw [← map_point x]
  exact Ideal.map_mono hx

variable [Fintype ι] [Finite J] (f : J → MvPolynomial ι k)
  (hx : I ≤ pointIdeal x)
  (hf : localIdeal x (Ideal.span (Set.range f)) = localIdeal x I)

include hx hf in
/-- Theorem 12.4 at a rational point, with arbitrary local generators for
the matrix and a regular sequence for the codimension. -/
theorem smooth_iff (rs : List (Ambient x)) (hr : IsRegular (Ambient x) rs)
    (hi : Ideal.ofList rs = localIdeal x I) :
    Algebra.FormallySmooth k (Chart x I) ↔ (jacobian x f).rank = rs.length := by
  letI := chart_nontrivial x I hx
  have hs : Function.Surjective (algebraMap (Ambient x) (Chart x I)) := Ideal.Quotient.mk_surjective
  letI := IsLocalRing.of_surjective' (algebraMap (Ambient x) (Chart x I)) hs
  have he : localIdeal x (Ideal.span (Set.range f)) = RingHom.ker
      (algebraMap (Ambient x) (Chart x I)) := hf.trans Ideal.mk_ker.symm
  have hc := cotangent_dimension x hs f he
  obtain ⟨hl, hd⟩ := regular_dimension x rs hr
  rw [hi] at hd
  rw [polynomial_quotient_iff x (Ambient x) hs, hd, Nat.cast_inj]
  omega

end SHIGURE.FirstOrder
