import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Base change of finite presentations (Appendix C.9, Lemma C.11)

## Implementation notes

We place the scalar algebra on the left so that `LinearMap.baseChange` gives
the tensor product its standard scalar action. The coordinate equivalences
`TensorProduct.piScalarRight` identify the relation map in the original
coordinates. Choosing arbitrary bases here would obscure the entrywise map
needed to compare minors in C.11.
-/

namespace SHIGURE.Fitting

open TensorProduct

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Coordinate comparison for C.11. The finite coordinate sets index the
generators and relations, respectively, of the free modules in the presentation. -/
theorem mulVecLin_baseChange [DecidableEq m] [DecidableEq n] (D : Matrix m n R) :
    (D.map (algebraMap R S)).mulVecLin ∘ₗ (piScalarRight R S S n).toLinearMap =
      (piScalarRight R S S m).toLinearMap ∘ₗ D.mulVecLin.baseChange S := by
  apply AlgebraTensorModule.ext
  intro s x
  change (D.map (algebraMap R S)).mulVec (piScalarRight R S S n (s ⊗ₜ[R] x)) =
    piScalarRight R S S m (s ⊗ₜ[R] D.mulVec x)
  funext i
  simp only [piScalarRight_apply, piScalarRightHom_tmul, Matrix.mulVec, dotProduct,
    Matrix.map_apply, Algebra.smul_def, map_sum, map_mul, Finset.sum_mul, mul_assoc]

/-- The base change step of C.11. Surjectivity and exactness express that
`D` presents `M`. Right exactness transports this presentation along any
commutative algebra map, including nonflat ones. -/
theorem presentation_baseChange {M : Type*} [AddCommGroup M] [Module R M]
    (D : Matrix m n R) (p : (m → R) →ₗ[R] M)
    (hp : Function.Surjective p) (he : Function.Exact D.mulVecLin p) :
    ∃ q : (m → S) →ₗ[S] (S ⊗[R] M), Function.Surjective q ∧
      Function.Exact (D.map (algebraMap R S)).mulVecLin q := by
  classical
  have hs : Function.Surjective (p.baseChange S) := LinearMap.lTensor_surjective S hp
  have hx : Function.Exact (D.mulVecLin.baseChange S) (p.baseChange S) :=
    lTensor_exact S he hp
  refine ⟨(p.baseChange S).comp (piScalarRight R S S m).symm.toLinearMap,
    hs.comp (piScalarRight R S S m).symm.surjective, ?_⟩
  refine Function.Exact.of_ladder_linearEquiv_of_exact
    (e₃ := LinearEquiv.refl S (S ⊗[R] M)) (mulVecLin_baseChange S D) ?_ hx
  apply LinearMap.ext
  intro x
  change p.baseChange S ((piScalarRight R S S m).symm (piScalarRight R S S m x)) =
    p.baseChange S x
  rw [LinearEquiv.symm_apply_apply]

end SHIGURE.Fitting
