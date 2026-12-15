import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionPair
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The kernel of the diagonal after base change (Appendix C.8, Proposition C.10)

Implementation notes. Right exactness identifies each tensor image in
`S ⊗[R] M` with the kernel of the corresponding quotient map after base change.
Distributing the tensor product over the pair of quotients lets us compute
the preimage of the diagonal kernel on representatives in `S ⊗[R] M`.
-/

namespace SHIGURE.Intersection
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
  (S : Type u) [CommRing S] [Algebra R S] (U V : Submodule R M)

/-- Right exactness computes the image `U.baseChange S` of the tensor of the inclusion
even when tensoring does not preserve injectivity. -/
theorem ker_mkQ_baseChange : LinearMap.ker (U.mkQ.baseChange S) = U.baseChange S := by
  have h : Function.Exact (U.subtype.baseChange S) (U.mkQ.baseChange S) :=
    lTensor_exact S (LinearMap.exact_subtype_mkQ U) U.mkQ_surjective
  exact h.linearMap_ker_eq

/-- In C.10 a representative maps to zero under the tensor of `diagonal` precisely
when its two quotient classes vanish, giving the numerator of the intersection quotient. -/
theorem diagonal_kernel (x : S ⊗[R] M) :
    (diagonal U V).baseChange S (((U ⊓ V : Submodule R M).mkQ.baseChange S) x) = 0 ↔
      x ∈ U.baseChange S ⊓ V.baseChange S := by
  have h : TensorProduct.prodRight R S S (M ⧸ U) (M ⧸ V)
      ((diagonal U V).baseChange S (((U ⊓ V : Submodule R M).mkQ.baseChange S) x)) =
      (U.mkQ.baseChange S x, V.mkQ.baseChange S x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [map_zero, Prod.mk_zero_zero]
    | tmul s m => simp only [LinearMap.baseChange_tmul, diagonal_mk, TensorProduct.prodRight_tmul]
    | add x y hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]
  rw [← (TensorProduct.prodRight R S S (M ⧸ U) (M ⧸ V)).map_eq_zero_iff,
    h, Prod.mk_eq_zero, ← ker_mkQ_baseChange S U, ← ker_mkQ_baseChange S V,
    Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]

end SHIGURE.Intersection
