import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIncludedColumn

/-! # The native coefficient unit on actual columns

## Implementation notes

Read the total unit in its model fiber and use naturality
of the free source comparison at the original column.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y Z : Scheme.{u}} {n : ℕ}

/-- For Definition 8.5 the unit of the coefficient action of
Theorem 8.6 returns every original labelled column. -/
theorem pullbackPoint_unit {A : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (p : Points (Marked.freeModuleSheaf X n) A) :
    map (Marked.freeModuleSheaf X n) ((nativePolynomialPullbackUnit X).hom.app A)
      (pullbackPoint (𝟙 X) n p) = p := by
  rcases A with ⟨S, A⟩
  rcases p with ⟨s, p⟩
  rw [nativePolynomialPullbackUnit_hom]
  have e := inclusion_map (S := S)
    ((LocallyFreePolynomialModels.pullbackId (T := S.obj) X).hom.app A) s
    (pullFreeColumn (𝟙 X) p)
  exact e.trans (congrArg (fun t => (⟨s, t⟩ : Points (Marked.freeModuleSheaf X n) ⟨S, A⟩))
    (pullFreeColumn_unit p))

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
