import Formal.SHIGURE.Part4.DeformationsObstructions.PatchMinor
import Mathlib.RingTheory.Extension.Cotangent.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The equation generators of the conormal module in Theorem 12.21(3)

## Implementation notes

Use the original list of equations to span the conormal module.
A basis for this module would impose extra hypotheses at points
outside the open locus where the minor is invertible.
-/

noncomputable section
namespace SHIGURE.SmoothPatch
universe u v w t r z
open MvPolynomial Matrix Algebra Extension
open scoped Ideal.Quotient
variable {B : Type u} [CommRing B] {V : Type v} {n : ℕ} (F : Fin n → MvPolynomial V B)

/-- The presentation used before inverting any minor. -/
def generators : Generators B (Base F) V :=
  Generators.ofAlgHom (Ideal.Quotient.mkₐ B (relations F)) Ideal.Quotient.mk_surjective

/-- Values of the variables for this presentation. -/
theorem generators_val : (generators F).val = coords F := rfl

/-- The equations generate the relation ideal of the presentation. -/
theorem span_eq : Ideal.span (Set.range F) = (generators F).toExtension.ker :=
  ((Generators.ker_ofAlgHom (Ideal.Quotient.mkₐ B (relations F))
    Ideal.Quotient.mk_surjective).trans Ideal.mk_ker).symm

/-- Each relation defines a class modulo the square of the relation ideal. -/
def relation (i : Fin n) : (generators F).toExtension.Cotangent :=
  Cotangent.mk ⟨F i,(span_eq F).le (Ideal.subset_span (Set.mem_range_self i))⟩

/-- Representative of each specified conormal class in the generators. -/
theorem relation_eq (i : Fin n) :
    relation F i =
      Cotangent.mk ⟨F i,(span_eq F).le (Ideal.subset_span (Set.mem_range_self i))⟩ := rfl

/-- The relations span even in the presence of syzygies. -/
theorem onto : Function.Surjective (Fintype.linearCombination (Base F) (relation F)) := by
  rw [← span_range_eq_top_iff_surjective_fintypeLinearCombination]
  exact Cotangent.span_eq_top_of_span_eq_ker (P := (generators F).toExtension) F (span_eq F)

end SHIGURE.SmoothPatch
