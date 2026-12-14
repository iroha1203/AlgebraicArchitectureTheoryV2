import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFixedOverlapExampleDiagram
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelCategory

/-! # The signed quadratic example with all four original sorts of marks -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidateComparisonFrames ActualModelExamples SheafPolynomialTwoThreeDescentExamples

/-- Add one loop without relations to put both Definition 8.5 shared incidences alongside the signed
fixed maps. -/
private abbrev markedShape : FiniteDiagramPresentation where
  Vertex := Unit
  quiver := ⟨fun _ _ => Unit⟩
  vertexFinite := inferInstance
  generatorFinite := inferInstanceAs (Finite (Σ _ : Unit, Σ _ : Unit, Unit))
  RelationName := Empty
  relationFinite := inferInstance
  source r := nomatch r
  target r := nomatch r
  left r := nomatch r
  right r := nomatch r

/-- Keep the two signed fixed names, and add one actual mixed generator
with its original shared occurrences and an independent named section. -/
abbrev markedSpec : PolynomialDiagramSpec ℤ :=
  { spec with
    shape := markedShape
    interpretation _ := Interpretation.identity (spec.theory ())
    relationTyping r := nomatch r
    sharedSorts _ := {.parameter}
    sharedRanks _ _ _ := rfl
    inverseMark r := nomatch r
    Parameter := Unit
    parameterFinite := inferInstance
    parameterVertex _ := ()
    parameterSort _ := .state
    extraEquation i := nomatch i
    unitValue i := nomatch i }

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- Use the actual integral quadratic model, both original signed fixed
maps, the identity generator with its shared frame, and the original state unit column. -/
def markedDiagram : IndependentMarkedDiagram markedSpec integral where
  model _ := globalModel
  edge _ := (SheafPolynomialHom.id globalModel).toIdentityChange
  fixedMark b := diagram.fixedMark b
  sharedFrame _ s _ := baseFrame s
  sharedComm _ s _ := by
    change (baseFrame s).hom ≫ 𝟙 _ = (rankFrame rfl (baseFrame s)).hom
    simp only [rankFrame, eqToIso_refl, Iso.refl_trans, Category.comp_id]
  parameter _ := (baseFrame .state).hom

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FixedOverlapExample
