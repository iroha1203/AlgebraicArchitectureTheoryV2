import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinCoverExample

/-! # The actual fixed pin of the whole quadratic identity comparison -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

private abbrev D := originalPairwise
private abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
private abbrev law := D.originalPointLocalLaws
private abbrev relations := polynomialCandidateTargetRelations_of_commonShape sameShape D.localDiagram law
private abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
private abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z :=
  Iso.refl _
private theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _
private theorem q (e : quadraticSpec.shape.Edge) :
    Theory.ofInterpretation (quadraticSpec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (quadraticSpec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rcases e with ⟨x, y, f⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

private noncomputable def endpointIdentity (z : quadraticSpec.shape.Vertex) :
    SheafPolynomialEndpointIso (a z) (D.globalModel z) (D.globalModel z) where
  onSort _ := Iso.refl _
  preserves := (SheafPolynomialHom.toIdentityChange (𝟙 (D.globalModel z))).preserves

private noncomputable def rawIdentity : PolynomialCandidateGlobalHom.Raw
    D.localDiagram D.localDiagram ρ law law a α ha q := by
  refine ⟨endpointIdentity, ?_⟩
  rintro ⟨x, y, f⟩ s
  change (D.localDiagram.descendedChange law ⟨x, y, f⟩).onSort s ≫ 𝟙 _ =
    (𝟙 _ ≫ (D.localDiagram.descendedChange law ⟨x, y, f⟩).onSort s) ≫ 𝟙 _
  simp only [Category.comp_id, Category.id_comp]

/-- The identity carrier isomorphisms extend over both original generators
and their relations in the actual descended quadratic Execution. -/
noncomputable def originalQuadraticIdentityComparison :
    PolynomialCandidateGlobalHom.Whole D.localDiagram D.localDiagram ρ law law relations α :=
  PolynomialCandidateGlobalHom.toWhole D.localDiagram D.localDiagram ρ law law relations a α ha q rawIdentity

private theorem readIdentity (z : quadraticSpec.shape.Vertex) :
    D.originalWholeEndpoint D sameShape a α ha originalQuadraticIdentityComparison z = endpointIdentity z :=
  congrArg (fun c : PolynomialCandidateGlobalHom.Raw D.localDiagram D.localDiagram ρ law law a α ha q =>
    c.val z) (PolynomialCandidateGlobalHom.ofWhole_toWhole D.localDiagram D.localDiagram ρ law law relations
      a α ha q rawIdentity)

/-- The native whole comparison reads the identity on every carrier of
the same original descended vertex. -/
theorem originalQuadraticIdentityComparison_onSort (z : quadraticSpec.shape.Vertex)
    (s : (quadraticSpec.signature z).SortType) :
    ((D.originalWholeEndpoint D sameShape a α ha originalQuadraticIdentityComparison z).onSort s).hom =
      𝟙 ((D.globalModel z).str.carrier s) :=
  congrArg (fun c => (c.onSort s).hom) (readIdentity z)

private abbrev block : quadraticSpec.FixedBlock := ()

/-- The actual whole comparison fixes every original quadratic fixed pin
on the global model whose two chart restrictions are D(2) and D(3). -/
theorem originalQuadraticIdentityComparison_preserves_fixedPin
    (s : (quadraticSpec.fixedSignature block).SortType) :
    D.originalFixedComparisonPin block s ≫
        ((D.originalWholeEndpoint D sameShape a α ha originalQuadraticIdentityComparison
          (quadraticSpec.fixedVertex block)).onSort ((quadraticSpec.fixedNames block).val.onSort s)).hom =
      D.originalFixedComparisonPin block s := by
  rw [readIdentity]
  exact Category.comp_id _

end SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples
