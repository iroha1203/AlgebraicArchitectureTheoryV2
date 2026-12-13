import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateGlobalComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonShape
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointGlobalRecovery

/-! # Actual matched original pins on the whole comparison -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P Q : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL P T C) (F : RawPairwiseGL Q T E)
    (shape : P.shape = Q.shape)

/-- Use the shape equality to locate the translated target vertex for each Definition 8.5 pin pair.
-/
private abbrev comparisonQuiver := PolynomialCandidateCommonShape.quiverOfEq shape

variable
    (a : ∀ z : P.shape.Vertex, Interpretation (P.theory z) (Q.theory ((comparisonQuiver shape).obj z)))
    (α : ∀ z : P.shape.Vertex, P.theory z ≅ Q.theory ((comparisonQuiver shape).obj z))
    (ha : ∀ z, Theory.ofInterpretation (a z) = (α z).hom)

local notation "lawD" => D.originalPointLocalLaws
local notation "lawF" => F.originalPointLocalLaws
local notation "targetRelations" =>
  polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF

/-- An actual matched pin has its original vertex and translated sort and
retains every source column at its prescribed arity. -/
structure RefinedPinPair where
  vertex : P.shape.Vertex
  sort : (P.signature vertex).SortType
  arity : ℕ
  source : Marked.freeModuleSheaf T.left arity ⟶ (D.globalModel vertex).str.carrier sort
  target : Marked.freeModuleSheaf T.left arity ⟶
    (F.globalModel ((comparisonQuiver shape).obj vertex)).str.carrier ((a vertex).onSort sort)

/-- For Definition 8.5 pin equations, reindex the lawful target diagram along the given shape
equality. -/
private abbrev targetDiagram :=
  PolynomialCandidateGlobalHom.targetDiagram F.localDiagram (comparisonQuiver shape) lawF targetRelations

/-- The original whole comparison fiber in the two actual descended diagrams. -/
abbrev NativeWhole :=
  {W : D.localDiagram.descendedDiagram lawD ≅ targetDiagram F shape //
    ∀ z : P.shape.Vertex, (TotalEndpointIso.ofIso
      (W.app ((Quotient.functor P.shape.NamedRelation).obj z))).theoryIso = ObjectProperty.isoMk _ (α z)}

/-- Read the bounded native endpoint of the whole comparison at the original vertex. -/
abbrev nativeEndpoint (W : NativeWhole D F shape α) (z : P.shape.Vertex) :=
  PolynomialCandidateGlobalHom.readEndpoint D.localDiagram F.localDiagram (comparisonQuiver shape)
    lawD lawF targetRelations a α ha W z

variable (pin : RefinedPinPair D F shape a)

/-- The native endpoint maps the given source module map to the matched target module map. -/
abbrev originalPinEquation (W : NativeWhole D F shape α) : Prop :=
  pin.source ≫ ((nativeEndpoint D F shape a α ha W pin.vertex).onSort pin.sort).hom = pin.target

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.RawPairwiseGL
