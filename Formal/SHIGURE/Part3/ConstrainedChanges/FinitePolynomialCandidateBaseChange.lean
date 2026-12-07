import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.FinitePolynomialDiagramResidualChart
import Mathlib.RingTheory.TensorProduct.Maps

/-! # Arbitrary coefficient bases for the original whole-candidate chart

The original polynomial input P remains over k. The relative candidate
coordinate ring is R tensor_k P.chart.CoordinateRing. Its points are all
original independent P diagrams on every R-algebra, by the actual tensor
universal property and the completed original candidate correspondence.
No realization over R is required to descend to k.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialCandidateBaseChange

open CategoryTheory PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates
open scoped TensorProduct

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)

/-- The original whole-candidate coordinate ring after arbitrary k-to-R
base change, without changing P or imposing flatness on R. -/
abbrev BaseRing := R ⊗[k] P.chart.CoordinateRing

variable {S : Type u} [CommRing S] [Algebra R S] [Algebra k S] [IsScalarTower k R S]

/-- The actual tensor universal property identifies R-relative ring points
with all original k-relative candidate ring points. -/
def ringPointEquiv :
    (BaseRing (R := R) P →ₐ[R] S) ≃ (P.chart.CoordinateRing →ₐ[k] S) where
  toFun f := (f.restrictScalars k).comp Algebra.TensorProduct.includeRight
  invFun f := Algebra.TensorProduct.lift (Algebra.ofId R S) f (fun _ _ => Commute.all _ _)
  left_inv f := by
    apply Algebra.TensorProduct.ext
    · ext
    · exact Algebra.TensorProduct.lift_comp_includeRight _ _ _
  right_inv f := Algebra.TensorProduct.lift_comp_includeRight _ _ _

/-- Every independent original whole diagram is represented over the
arbitrary coefficient base R, including its original fixed data and units. -/
def semanticPointEquiv :
    (BaseRing (R := R) P →ₐ[R] S) ≃ SemanticDiagram P S :=
  (ringPointEquiv (R := R) P).trans P.ringPointSemanticEquiv

/-- The original P input supplies its universal independent diagram after
base change to R. The fixed realization over R is not supplied here. -/
def universalDiagram : SemanticDiagram P (BaseRing (R := R) P) :=
  P.ringPointSemanticEquiv Algebra.TensorProduct.includeRight

/-- All original independent diagrams occur at the same base-changed
coordinate ring; this is the actual inverse, not an image condition. -/
theorem semanticPointEquiv_surjective :
    Function.Surjective (semanticPointEquiv (R := R) (S := S) P) :=
  (semanticPointEquiv (R := R) (S := S) P).surjective

/-- The universal relative point reads the same original independent
diagram, rather than selecting an isomorphic replacement. -/
theorem universalDiagram_at_identity :
    semanticPointEquiv (R := R) P
        (AlgHom.id R (BaseRing (R := R) P)) = universalDiagram (R := R) P := rfl

end SHIGURE.ConstrainedChanges.FinitePolynomialCandidateBaseChange
