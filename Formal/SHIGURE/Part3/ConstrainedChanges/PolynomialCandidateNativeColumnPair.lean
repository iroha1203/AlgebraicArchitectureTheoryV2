import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativePullbackPairHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIncludedColumn

/-! # The native coefficient compositor on actual columns

## Implementation notes

Read the total comparison in its model fiber and use naturality
of the free source comparison at the original column.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates Pseudofunctor.CoGrothendieck
open PolynomialCandidateIndependent.IndependentMarkedDiagram

variable {X Y Z : Scheme.{u}} {n : ℕ}

/-- For Definition 8.5 the compositor of the coefficient action of
Theorem 8.6 takes the two pulled columns to the direct restriction. -/
theorem pullbackPoint_pair (f : Y ⟶ X) (g : Z ⟶ Y)
    {A : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (p : Points (Marked.freeModuleSheaf X n) A) :
    map (Marked.freeModuleSheaf Z n) ((nativePullbackPair f g).hom.app A)
      (pullbackPoint g n (pullbackPoint f n p)) = pullbackPoint (g ≫ f) n p := by
  rcases A with ⟨S, A⟩
  rcases p with ⟨s, p⟩
  rw [nativePullbackPair_hom]
  have e := inclusion_map (S := S)
    ((LocallyFreePolynomialModels.pullbackComp (T := S.obj) f g).hom.app A) s
    (pullFreeColumn g (pullFreeColumn f p))
  exact e.trans (congrArg (fun t => (⟨s, t⟩ : Points (Marked.freeModuleSheaf Z n)
    ⟨S, A.pullback (g ≫ f)⟩)) (pullFreeColumn_pair f g p))

end SHIGURE.ConstrainedChanges.PolynomialCandidateNativePins
