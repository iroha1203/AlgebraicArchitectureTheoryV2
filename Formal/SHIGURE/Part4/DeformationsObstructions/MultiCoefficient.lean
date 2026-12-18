import Formal.SHIGURE.Part4.DeformationsObstructions.MultiProjection
import Formal.SHIGURE.Part4.HomologicalFoundations.SquareKernel

/-! # The scalar coefficient in the two square-zero kernels of Theorem 12.16 -/

noncomputable section
namespace SHIGURE.Mixed
universe u v w
variable {k B : Type u} [CommRing k] [CommRing B] [Algebra k B]
open Algebra SquareZero
namespace TopLine
variable (L : TopLine k B)

/-- Package the actual quotient as an extension in Theorem 12.2. -/
abbrev extension := Extension.ofSurjective L.project L.onto

/-- The class of a scalar multiple of the highest monomial. -/
def put (t : k) : L.extension.Cotangent :=
  Extension.Cotangent.mk (P := L.extension)
    ⟨L.line t,show L.line t ∈ RingHom.ker L.project by
      rw [L.kernel,L.mem]
      exact ⟨t,rfl⟩⟩

/-- The kernel satisfies the hypothesis of the comparison in Setting 12.1. -/
theorem square_extension : L.extension.ker ^ 2 = ⊥ := L.square_zero

/-- In the original ring, this class is exactly the indicated monomial. -/
theorem include_put (t : k) :
    includeCoeff L.square_extension (L.put t) = L.line t :=
  includeCoeff_mk _ _

/-- Every coefficient has a unique scalar representative. -/
theorem bijective : Function.Bijective L.put := by
  constructor
  · intro x y h
    apply L.faithful
    rw [← L.include_put,h,L.include_put]
  · intro m
    have hm : includeCoeff L.square_extension m ∈ RingHom.ker L.project :=
      reduce_coeff L.square_extension m
    rw [L.kernel,L.mem] at hm
    obtain ⟨t,ht⟩ := hm
    exact ⟨t,includeCoeff_injective L.square_extension ((L.include_put t).trans ht)⟩

/-- The action of the quotient is evaluation at its origin. -/
theorem smul_put (x : L.Lower) (t : k) : x • L.put t = L.put (L.base x * t) := by
  obtain ⟨b,rfl⟩ := L.onto x
  apply includeCoeff_injective L.square_extension
  rw [L.include_put,L.base_project]
  exact (includeCoeff_smul L.square_extension b (L.put t)).trans
    (by rw [L.include_put]; exact L.scale b t)

end TopLine

end SHIGURE.Mixed
