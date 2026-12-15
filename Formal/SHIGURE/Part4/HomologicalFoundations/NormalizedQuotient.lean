import Formal.SHIGURE.Part4.HomologicalFoundations.NormalizedTor
import Formal.SHIGURE.Part4.HomologicalFoundations.TorZero
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Derived intersection of two quotient algebras (C.3 and Theorem 12.9)

Implementation notes. Homological degree n represents degree −n in (12.4).
Passing to the free module resolution before applying its augmentation
identifies degree zero without computing cycles in the simplicial algebra.
The usual tensor product comparison retains its algebra structure until
we use its underlying linear equivalence on homology.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory DerivedTensor
open scoped TensorProduct

universe u
variable {k : Type u} [CommRing k] (I J : Ideal k)

/-- The normalized complex of C.3 for the two residual ideals of (12.4). -/
abbrev quotientComplex : ChainComplex (ModuleCat.{u} k) ℕ :=
  intersectionComplex (CommAlgCat.of k (k ⧸ I)) (CommAlgCat.of k (k ⧸ J))

/-- The Tor comparison of C.3 for arbitrary quotient algebras in every degree. -/
def quotientTor (n : ℕ) :
    (quotientComplex I J).homology n ≅
      tor (ModuleCat.of k (k ⧸ I)) (ModuleCat.of k (k ⧸ J)) n :=
  intersectionTor (CommAlgCat.of k (k ⧸ I)) (CommAlgCat.of k (k ⧸ J)) n

/-- The classical intersection algebra in (12.4) is obtained by killing
the image of J in the first quotient. -/
def quotientTensorEquiv :
    (k ⧸ I) ⊗[k] (k ⧸ J) ≃ₐ[k] k ⧸ (I ⊔ J) :=
  ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot (k ⧸ I) J).symm.restrictScalars k).trans
    (DoubleQuot.quotQuotEquivQuotSupₐ k I J)

/-- Degree zero in (12.4) recovers the classical intersection for every
pair of ideals, via the augmentation of the free resolution of k/I. -/
def quotientZero :
    (quotientComplex I J).homology 0 ≅ ModuleCat.of k (k ⧸ (I ⊔ J)) :=
  intersectionFree (CommAlgCat.of k (k ⧸ I)) (CommAlgCat.of k (k ⧸ J)) 0 ≪≫
    zeroIso (resolution (ModuleCat.of k (k ⧸ I))) (ModuleCat.of k (k ⧸ J)) ≪≫
    (quotientTensorEquiv I J).toLinearEquiv.toModuleIso

end SHIGURE.PolynomialResolution
