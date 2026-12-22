import Formal.SHIGURE.Part7.LocalReconstruction.ProjectiveModuleTables
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialFrames

/-! # Projective graph values in affine coordinates

## Implementation notes

On an affine chart the coefficient test starts as an algebra over the
ring of the open. Full faithfulness of Spec gives its scalar structure
over the original ring, with the very same test scheme. This lets us
evaluate the recovered polynomial on actual extended module elements
and compare different frames without choosing a global basis.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveTests

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent
  SheafPolynomial MvPolynomial
open scoped TensorProduct

noncomputable section

variable {R : Type u} [CommRing R] {M N : ModuleCat.{u} R}
  [Module.Finite R M] [Module.Projective R M]
  [Module.Finite R N] [Module.Projective R N]

/-- Reindex the points of a single test along equality of the structure maps. -/
private def overPoints {X : Scheme.{u}} (E : X.Modules) {Y : Scheme.{u}}
    {g h : Y ⟶ X} (e : g = h) : ModulePoint E g ≃ ModulePoint E h :=
  Equiv.cast (congrArg (ModulePoint E) e)

/-- Reindexing commutes with every scheme-test operation. -/
private theorem overPoints_app {X : Scheme.{u}} {E F : X.Modules}
    (K : SheafPolynomial.Graph E F) {Y : Scheme.{u}} {g h : Y ⟶ X}
    (e : g = h) (x : ModulePoint E g) :
    overPoints F e (K.app Y g x) = K.app Y h (overPoints E e x) := by
  subst h
  rfl

variable (U : (Spec (.of R)).affineOpens) {ι κ : Type u} [Finite ι] [Finite κ]
  (b : SectionFrame (sheaf M) U.1 ι) (c : SectionFrame (sheaf N) U.1 κ)
  (S : Type u) [CommRing S] [Algebra Γ(Spec (.of R), U.1) S]

/-- The scalar map of the composite from the chart test to the base spectrum. -/
def chartAlgebra : Algebra R S :=
  (Scheme.Spec.preimage (sheafAffineAlgebraTest U S)).unop.hom.toAlgebra

/-- With this scalar action the two tests agree as maps over the base. -/
theorem affine_chart :
    letI := chartAlgebra U S
    affine R S = sheafAffineAlgebraTest U S :=
  Scheme.Spec.map_preimage _

/-- The actual tensor of a finite projective module in a chosen chart frame. -/
def tensorCoordinates :
    letI := chartAlgebra U S
    S ⊗[R] M ≃ (ι → S) :=
  letI := chartAlgebra U S
  (spectrumPoints M S).trans ((overPoints (sheaf M) (affine_chart U S)).trans
    (sheafAffineAlgebraPointEquiv (sheaf M) (sheaf_finite M).quasiCoherent U b S))

/-- Composition of the tensor, reindexing and frame comparisons, keeping
the structure maps out of the coordinate cancellation. -/
private theorem coordinates_app {A B C D E F V W : Type u}
    (i : A ≃ C) (j : B ≃ D) (p : C ≃ E) (q : D ≃ F) (a : E ≃ V) (b : F ≃ W)
    (f : A → B) (g : C → D) (h : E → F) (k : V → W) (x : A)
    (v : j (f x) = g (i x)) (w : q (g (i x)) = h (p (i x)))
    (r : ∀ z, k z = b (h (a.symm z))) :
    k ((i.trans (p.trans a)) x) = (j.trans (q.trans b)) (f x) := by
  simp only [r, Equiv.trans_apply, Equiv.symm_apply_apply, v, w]

/-- Evaluation in local coordinates gives precisely the original table
value, with scalars restricted along the chart map. No degree bound
or free module on the whole spectrum is required. -/
theorem tensorCoordinates_app (G : ProjectiveTests.Graph M N) :
    letI := chartAlgebra U S
    ∀ x : S ⊗[R] M, ((toSheaf G).chart (sheaf_finite M).quasiCoherent
      (sheaf_finite N).quasiCoherent U b c).app S (tensorCoordinates U b S x) =
        tensorCoordinates U c S (G.app S x) := by
  letI alg := chartAlgebra U S
  intro x
  have value := toTensor_app (toSheaf G) S x
  rw [toTensor_toSheaf] at value
  have step := coordinates_app (spectrumPoints M S) (spectrumPoints N S)
    (overPoints (sheaf M) (affine_chart U S)) (overPoints (sheaf N) (affine_chart U S))
    (sheafAffineAlgebraPointEquiv (sheaf M) (sheaf_finite M).quasiCoherent U b S)
    (sheafAffineAlgebraPointEquiv (sheaf N) (sheaf_finite N).quasiCoherent U c S)
    (G.app S) ((toSheaf G).app _ (affine R S))
    ((toSheaf G).app _ (sheafAffineAlgebraTest U S))
    (((toSheaf G).chart (sheaf_finite M).quasiCoherent
      (sheaf_finite N).quasiCoherent U b c).app S)
    x value (overPoints_app (toSheaf G) (affine_chart U S) (spectrumPoints M S x))
    ((toSheaf G).chart_app (sheaf_finite M).quasiCoherent
      (sheaf_finite N).quasiCoherent U b c S)
  dsimp only [alg] at step
  unfold tensorCoordinates
  exact step

/-- Read the operation on the generic tensor. This uses the algebra tables
and the two frame bijections, independently of any polynomiality test. -/
def tensorPolynomial (G : ProjectiveTests.Graph M N) :
    κ → MvPolynomial ι Γ(Spec (.of R), U.1) :=
  let P := MvPolynomial ι Γ(Spec (.of R), U.1)
  letI := chartAlgebra U P
  tensorCoordinates U c P (G.app P ((tensorCoordinates U b P).symm X))

/-- Reading the generic tensor gives the chart polynomial of the
assembled sheaf operation in both bounded and unbounded cases. -/
theorem tensorPolynomial_eq (G : ProjectiveTests.Graph M N) :
    tensorPolynomial U b c G =
      ((toSheaf G).chart (sheaf_finite M).quasiCoherent
        (sheaf_finite N).quasiCoherent U b c).polynomial := by
  let P := MvPolynomial ι Γ(Spec (.of R), U.1)
  have h := tensorCoordinates_app U b c P G ((tensorCoordinates U b P).symm X)
  simp only [P, Equiv.apply_symm_apply] at h
  unfold tensorPolynomial
  exact h.symm

/-- The frame polynomial reads each output coordinate by substitution
at the coordinates of the extended tensor. -/
theorem tensorPolynomial_aeval (G : ProjectiveTests.Graph M N) :
    letI := chartAlgebra U S
    ∀ (x : S ⊗[R] M) (j : κ), aeval (tensorCoordinates U b S x)
      (tensorPolynomial U b c G j) = tensorCoordinates U c S (G.app S x) j := by
  letI := chartAlgebra U S
  intro x j
  rw [tensorPolynomial_eq, Polynomial.Graph.aeval_polynomial, tensorCoordinates_app]

/-- Theorem 22.2a(3). In a new frame the polynomial read on the
generic tensor is obtained by precomposing with the input change
and postcomposing with the inverse output change. -/
theorem tensorPolynomial_frame {ι' κ' : Type u} [Finite ι'] [Finite κ']
    (b' : SectionFrame (sheaf M) U.1 ι') (c' : SectionFrame (sheaf N) U.1 κ')
    (G : ProjectiveTests.Graph M N) (j : κ') :
    tensorPolynomial U b' c' G j =
      aeval (fun k => aeval (frame (sheaf_finite M).quasiCoherent U b b').graph.polynomial
        (tensorPolynomial U b c G k))
        ((frame (sheaf_finite N).quasiCoherent U c' c).graph.polynomial j) := by
  simp only [tensorPolynomial_eq]
  exact (toSheaf G).polynomial_frame _ _ U b c b' c' j

/-- The degree test can be performed solely on the polynomials read
from the algebra tables on generic tensors, on every affine frame.
In the reverse direction the two quasi-coherence proofs coincide by
proof irrelevance with those supplied by finite projectivity. -/
theorem bounded_iff_tensor (G : ProjectiveTests.Graph M N) (d : ℕ) :
    G.Bounded d ↔
      ∀ (V : (Spec (.of R)).affineOpens) (α β : Type u) [Finite α] [Finite β]
        (a : SectionFrame (sheaf M) V.1 α) (z : SectionFrame (sheaf N) V.1 β)
        (j : β), (tensorPolynomial V a z G j).totalDegree ≤ d := by
  constructor
  · intro h V α β _ _ a z j
    rw [tensorPolynomial_eq]
    exact (Polynomial.Graph.bounded_iff _ d).mp
      (h (sheaf_finite M).quasiCoherent (sheaf_finite N).quasiCoherent V α β a z) j
  · intro h _ _ V α β _ _ a z
    apply (Polynomial.Graph.bounded_iff _ d).mpr
    intro j
    rw [← tensorPolynomial_eq]
    exact h V α β a z j

end

end SHIGURE.Reconstruction.ProjectiveTests
