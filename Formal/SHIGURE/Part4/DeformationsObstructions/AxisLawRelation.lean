import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawRing
import Formal.SHIGURE.Part4.DeformationsObstructions.AxisLawPrincipal

/-! # The relation of the nodal chart in Proposition 12.23 -/

noncomputable section
namespace SHIGURE.AxisLaw
universe u v w t r z
open FirstOrder FirstOrder.Axes Jet
open scoped Polynomial
variable (k : Type u) [Field k]
open Algebra

/-- The canonical two-generator presentation of the original chart. -/
def node : Generators k (Plane k) (Fin 2) :=
  Generators.ofAlgHom (Ideal.Quotient.mkₐ k (equations k)) Ideal.Quotient.mk_surjective

/-- The kernel consists of multiples of xy. -/
theorem node_kernel :
    (node k).toExtension.ker = Ideal.span {law k ()} := by
  refine (Generators.ker_ofAlgHom (Ideal.Quotient.mkₐ k (equations k))
    Ideal.Quotient.mk_surjective).trans (Ideal.mk_ker.trans ?_)
  unfold equations law
  rw [Set.range_const]

/-- Retain the single relation in the actual presentation kernel. -/
def relation : (node k).toExtension.ker :=
  ⟨law k (), by rw [node_kernel]; exact Ideal.subset_span (Set.mem_singleton _)⟩

/-- Give the conormal module its basis over the quotient algebra. -/
def conormal : Plane k ≃ₗ[Plane k] (node k).toExtension.Cotangent :=
  letI : IsDomain (node k).toExtension.Ring :=
    inferInstanceAs (IsDomain (MvPolynomial (Fin 2) k))
  principal _ (relation k) (show law k () ≠ 0 from
    mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)) (node_kernel k)

/-- The basis element is exactly the original relation class. -/
theorem conormal_one : conormal k 1 = Extension.Cotangent.mk (relation k) :=
  one_smul (Plane k) (Extension.Cotangent.mk (relation k))

end SHIGURE.AxisLaw
