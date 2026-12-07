import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialCandidateChartNaturality
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramSupportedContexts

/-! # The actual coefficient algebra map for a supported diagram context

Restricting the universal original diagram determines the map from the
supported context chart algebra to the original whole chart algebra.
Specializing this map gives exactly the actual restricted diagram.

## Implementation notes

Pointwise restriction at separately chosen test algebras gives individual
point maps. Representing those restrictions requires one relative algebra map
whose specializations recover every point map. The universal diagram is the semantic diagram at the identity ring point.
Every relative ring point is a specialization of that point. Restricting the
universal diagram therefore determines a single relative algebra map, and
the original context/base-change equality identifies its specializations
with the supported restriction of each original diagram.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialCandidateBaseChange

open CategoryTheory PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates

variable {k R S S' : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing S']
  [Algebra k R] [Algebra k S] [Algebra k S'] [Algebra R S] [Algebra R S']
  [IsScalarTower k R S] [IsScalarTower k R S'] (P : PolynomialDiagramSpec k)

/-- The relative original ring points specialize by precomposition with the
same candidate coordinate algebra; this is the existing k-relative naturality
through the tensor universal property. -/
theorem semanticPointEquiv_relative_natural (f : S →ₐ[R] S')
    (g : BaseRing (R := R) P →ₐ[R] S) :
    (semanticDiagramCoefficientFunctor (P := P) (f.restrictScalars k)).obj
        (semanticPointEquiv (R := R) P g) = semanticPointEquiv (R := R) P (f.comp g) :=
  ringPointSemanticEquiv_natural P (f.restrictScalars k) (ringPointEquiv (R := R) P g)

end SHIGURE.ConstrainedChanges.FinitePolynomialCandidateBaseChange

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory DeclarationContext PolynomialRealizations SemanticChanges
  SemanticChanges.SetTheory SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
  (trees : DiagramPathTrees P)
  (closed : (diagramPathChoices P trees).Closed (fun v => U (show P.shape.Vertex from v)))
  (fixedSorts : ∀ f s, Declaration.sort ((P.fixedNames f).val.onSort s) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedTotals : ∀ f t, Declaration.total ((P.fixedNames f).val.onTotal t) ∈
    (U (P.fixedVertex f)).declarations)
  (fixedQuantities : ∀ f q, Declaration.quantity ((P.fixedNames f).val.onQuantity q) ∈
    (U (P.fixedVertex f)).declarations)
  (extraSupport : ∀ j, (↑(P.extraEquation j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)
  (unitSupport : ∀ j, (↑(P.unitValue j).vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U)

local notation "Cctx" => supportedDiagramSpec P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport
local notation "ctx" => diagramContextSemantic P U trees closed fixedSorts fixedTotals
  fixedQuantities extraSupport unitSupport

/-- The relative context chart algebra maps into the original chart algebra
by reading the actual supported restriction of the universal original diagram. -/
def supportedDiagramRelativeChartMap : BaseRing (R := R) Cctx →ₐ[R] BaseRing (R := R) P :=
  (semanticPointEquiv (R := R) Cctx).symm (ctx (universalDiagram (R := R) P))

/-- Every original whole ring point restricts along the same chart algebra
map. The actual context diagram is recovered with all its retained data. -/
theorem supportedDiagramRelativeChartMap_specialize
    {S : Type u} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (f : BaseRing (R := R) P →ₐ[R] S) :
    semanticPointEquiv (R := R) Cctx
        (f.comp (supportedDiagramRelativeChartMap P U trees closed fixedSorts fixedTotals
          fixedQuantities extraSupport unitSupport)) =
      ctx (semanticPointEquiv (R := R) P f) := by
  let g := supportedDiagramRelativeChartMap (R := R) P U trees closed fixedSorts fixedTotals
    fixedQuantities extraSupport unitSupport
  have original := semanticPointEquiv_relative_natural (R := R)
    (S := BaseRing (R := R) P) (S' := S) P f (AlgHom.id R (BaseRing (R := R) P))
  rw [AlgHom.comp_id, universalDiagram_at_identity] at original
  have selected :=
    semanticPointEquiv_relative_natural (R := R) (S := BaseRing (R := R) P) (S' := S) Cctx f g
  have universal : semanticPointEquiv (R := R) Cctx g = ctx (universalDiagram (R := R) P) :=
    (semanticPointEquiv (R := R) Cctx).apply_symm_apply _
  rw [universal] at selected
  exact selected.symm.trans
    ((diagramContextSemantic_baseChange P U trees closed fixedSorts fixedTotals fixedQuantities
      extraSupport unitSupport (universalDiagram (R := R) P) (f.restrictScalars k)).symm.trans
        (congrArg ctx original))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
