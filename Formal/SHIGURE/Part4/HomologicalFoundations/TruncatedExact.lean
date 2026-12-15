import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedSurjection
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedSquare
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedLift
import Formal.SHIGURE.Part4.HomologicalFoundations.TruncatedComplex

/-!
# The degree-one quotient in the truncation of the cotangent complex (C.1)

First realize a normalized one-form as the differential of a normalized
polynomial. For a form in the kernel its zeroth face comes from a relation
in the square of the augmentation ideal. Subtract a lift of that relation
whose differential vanishes. Both faces of the remaining polynomial vanish,
so exactness of the polynomial resolution gives the needed two-simplex.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Simplicial PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- Vanishing of the comparison is precisely the condition that a
normalized one-form comes from degree two. -/
theorem toRelation_exact :
    Function.Exact ((full A).d 2 1).hom (toRelation A) := by
  intro w
  constructor
  · intro hw
    obtain ⟨y, hy, he⟩ := normalized_form_lift A w
    change difference A (incl (forms A) 1 w) = 0 at hw
    rw [← he, difference_form, Algebra.Extension.Cotangent.mk_eq_zero_iff] at hw
    change polyFace A (0 : Fin 2) y - polyFace A (1 : Fin 2) y ∈
      (presentation A 0).ker ^ 2 at hw
    rw [hy, sub_zero] at hw
    obtain ⟨y', h₀, h₁, h'⟩ := square_preimage A _ hw
    obtain ⟨z, hz⟩ := form_boundary A (y - y') (by rw [map_sub, h₀, sub_self])
      (by rw [map_sub, hy, h₁, sub_self])
    rw [form_sub, h', sub_zero, he] at hz
    exact ⟨z, incl_injective (forms A) 1 hz⟩
  · rintro ⟨z, rfl⟩
    exact toRelation_d_two A z

/-- The quotient in homological degree one of the canonical truncation. -/
abbrev firstQuotient := (full A).X 1 ⧸ LinearMap.range ((full A).d 2 1).hom

/-- Precisely the quotient, before taking any further kernel, is the
conormal module of the standard polynomial presentation. -/
def quotientEquiv : firstQuotient A ≃ₗ[A] (presentation A 0).Cotangent :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.exact_iff.mp (toRelation_exact A)).symm).trans
    ((toRelation A).quotKerEquivOfSurjective (toRelation_surjective A))

/-- On classes the equivalence is induced by the same two faces. -/
theorem quotientEquiv_mk (w : (full A).X 1) :
    quotientEquiv A (Submodule.Quotient.mk w) = toRelation A w := rfl

end SHIGURE.Cotangent
