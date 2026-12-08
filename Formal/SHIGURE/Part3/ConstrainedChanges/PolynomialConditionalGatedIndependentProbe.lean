import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalIndependentIndexedFixedProbeEvaluation

/-! # The same fixed endpoint observation on the admitted original objects

## Implementation notes

The full-subcategory inclusion carries the original whole comparisons
and the selected named pin into the independent evaluator. The induced
endpoint-fiber map carries the given fixed-target isomorphism into that
same evaluation, allowing the probes to read both directions of the
transported full pin.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory RealizationFamilies PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalDiagramIndex P S same)
    (T : Over (Spec (.of k)))

/-- The native objects are originally specified marked diagrams satisfying the
original named path relations. All additional admission conditions are imposed on these objects. -/
abbrev IndependentLawfulObjects (i : I) :=
  {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations}

/-- Use the identical independent objects, with their original marked comparison category. -/
abbrev readIndependentLawfulObjects (i : I) (A : IndependentLawfulObjects (P := P) T i) := A

/-- The existing whole marked comparison category on these independent records. -/
abbrev independentLawfulGroupoid : Groupoid (Σ i, IndependentLawfulObjects (P := P) T i) :=
  independentMarkedGroupoid J (readIndependentLawfulObjects (P := P) T)

/-- Admission is an object property in that already fixed comparison category. -/
abbrev IndependentLawfulGate : Type (u + 1) :=
  @ObjectProperty (Σ i, IndependentLawfulObjects (P := P) T i)
    (independentLawfulGroupoid J T).toCategory.toCategoryStruct

variable (gate : IndependentLawfulGate J T)
    (edge : S.Edge) (side : EndpointChoice)
    (fixed : ModelGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left)))

/-- Read the actual named change on the admitted subcategory of independent
records. The change itself is already defined on the original path quotient. -/
def gatedIndependentIndexedEdge :
    letI := independentLawfulGroupoid J T
    ObjectProperty.FullSubcategory gate ⥤ ChangeGroupoid (TotalCategory (sheafPolynomialDiagramSemantics T.left)) :=
  letI := independentLawfulGroupoid J T
  (@ObjectProperty.ι _ (independentLawfulGroupoid J T).toCategory gate) ⋙ markedIndexedEdgeReadout
    (ofIndependentDiagrams (alignment := same) (readIndependentLawfulObjects (P := P) T))
    J.theory (independentNamedPins J (readIndependentLawfulObjects (P := P) T)) edge

variable (n : ℕ)
    (name : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.obj i)
    (arity : ∀ i, (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).rank i (name i) = n)
    {A B K : Type u} [CommRing K]
    (forward : ∀ s : fixed.of.base.obj.signature.SortType,
      A → EndpointScalarProbe (Marked.freeModuleSheaf T.left n) (fixed.of.fiber.str.carrier s))
    (reverse : ∀ s : fixed.of.base.obj.signature.SortType,
      B → EndpointScalarProbe (fixed.of.fiber.str.carrier s) (Marked.freeModuleSheaf T.left n))
    (coeff : K →+* Γ(T.left, ⊤)) (polynomial : MvPolynomial (A ⊕ B) K)
    (nameAction : ∀ {i j} (f : i ⟶ j),
      (originalFixedProbeLabels J (markedIndexedEndpointVertex edge side)).labels.map f (name i) = name j)

/-- Forget only the admission proof when reading the given probe. The given
record, its selected mark, and its whole endpoint identification are retained. -/
noncomputable def gatedIndependentIndexedProbe :
    letI := independentLawfulGroupoid J T
    RecordEndpointFiber (gatedIndependentIndexedEdge J T gate edge) side fixed ⥤ Discrete (Γ(T.left, ⊤) : Type u) := by
  let read := readIndependentLawfulObjects (P := P) T
  letI := independentLawfulGroupoid J T
  let edgeMap := markedIndexedEdgeReadout (ofIndependentDiagrams (alignment := same) read)
    J.theory (independentNamedPins J read) edge
  let chosen := side.functor (TotalCategory (sheafPolynomialDiagramSemantics T.left))
  let gateInclusion : ObjectProperty.FullSubcategory gate ⥤ (Σ i, IndependentLawfulObjects (P := P) T i) :=
    @ObjectProperty.ι _ (independentLawfulGroupoid J T).toCategory gate
  let inclusion : RecordEndpointFiber (gatedIndependentIndexedEdge J T gate edge) side fixed ⥤
      RecordEndpointFiber edgeMap side fixed :=
    endpointFiberMap (F := (gateInclusion ⋙ edgeMap) ⋙ chosen) (F' := edgeMap ⋙ chosen)
      gateInclusion (𝟭 _) ((Functor.associator gateInclusion edgeMap chosen).symm ≪≫
        (Functor.rightUnitor ((gateInclusion ⋙ edgeMap) ⋙ chosen)).symm)
      fixed fixed (Iso.refl fixed)
  exact inclusion ⋙ independentIndexedFixedProbeEvaluation J read edge side fixed n name arity
    forward reverse coeff polynomial nameAction

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
