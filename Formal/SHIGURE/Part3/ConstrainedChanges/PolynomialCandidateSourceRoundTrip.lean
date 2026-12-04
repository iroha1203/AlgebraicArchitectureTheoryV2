import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCoordinateNotation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceWords

/-! # Fixed coordinate notation for the original named word -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable {S : NamedSource V k}
variable (chosen : V.PreservationIndex → Prop)
variable (fixed : ∀ i, chosen i → V.signature.fixedSort (V.onSort i.1 (V.sourceOutput i)).val)

/-- Write assemble/read notation in selected coefficient-display
replacements, while retaining the original terms and their original names
and derivations in the fixed input. -/
def GeneratorTerms.roundTripPresentation (G : S.GeneratorTerms) : Presentation V.signature k :=
  let display := S.coordinateDisplay.coordinateRoundTripDisplay chosen fixed
  let references := ((display.presentation.appendEquations
    (referenceParameterRow S.geometry.referenceParameters)).appendEquations
    (referenceChartRow S.charts.declared)).appendEquations
    (referenceNativeComponentRow S.geometry.native S.geometry.referenceValue)
  (((references.appendIntrinsicEquations S.geometry.prescribedCoefficients.row).appendEquations
    S.namedRow).appendEquations G.nativeRow)

/-- The notation preserves the entire rule input, including the original
named, reference, and prescribed residual families. No authored chart is
required for the inserted notation. -/
theorem GeneratorTerms.roundTripPresentation_eq (G : S.GeneratorTerms) :
    G.roundTripPresentation chosen fixed = G.presentation := by
  unfold roundTripPresentation presentation NamedSource.presentation
    NamedSource.realizationPresentation NamedSource.referencePresentation
  dsimp only
  rw [S.coordinateDisplay.coordinateRoundTrip_presentation chosen fixed]

/-- The same semantic candidate satisfies the original input after
erasing assemble/read notation. -/
def GeneratorTerms.roundTripCandidate (G : S.GeneratorTerms) (c : k →+* R)
    (A : SemanticObject (G.roundTripPresentation chosen fixed) c) :
    SemanticObject G.presentation c :=
  ⟨A.val, (G.roundTripPresentation_eq chosen fixed) ▸ A.property⟩

/-- The actual word on the displayed candidate is a full original model
morphism. Its original operation terms and Law derivations are those of
the fixed source, with no auxiliary readout or assembly name inserted. -/
def Interpreted.wordModelHom_fromRoundTrip (I : S.Interpreted) (c : k →+* R)
    (A : SemanticObject (I.generator.roundTripPresentation chosen fixed) c)
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    let B := I.generator.roundTripCandidate chosen fixed c A
    I.modelAt c B a T ⟶ (I.wordInterpretation p).pullbackModel (I.modelAt c B b T) :=
  I.wordModelHom c (I.generator.roundTripCandidate chosen fixed c A) p

/-- The generated rule candidate with coordinate notation uses the full
original word at the identical evaluated datum. -/
def Interpreted.actualWordModelHom_fromRoundTrip (I : S.Interpreted) (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation (I.generator.roundTripPresentation chosen fixed) c))
    (T : Type u) [CommRing T] [Algebra R T] {a b : Fin V.vertexCount} (p : V.Word a b) :
    let A := (PolynomialRules.actualEvaluation (I.generator.roundTripPresentation chosen fixed) c).obj x
    let B := I.generator.roundTripCandidate chosen fixed c A
    I.modelAt c B a T ⟶ (I.wordInterpretation p).pullbackModel (I.modelAt c B b T) :=
  I.wordModelHom_fromRoundTrip chosen fixed c
    ((PolynomialRules.actualEvaluation (I.generator.roundTripPresentation chosen fixed) c).obj x) T p

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource
