import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalComparisonFixedPinCoverExample

/-! # The actual fixed pin of the whole quadratic identity comparison -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidatePointPairwise.QuadraticCoverExamples

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates GeneralQuadraticExamples
open SheafPolynomialTwoThreeDescentExamples RawPairwiseGL

/-- Use the quadratic descent data over D(2) and D(3) at both ends of the identity comparison in
Theorem 8.6. -/
private abbrev D := originalPairwise
/-- Reflexivity supplies the common presentation needed to read the quadratic identity in Theorem
8.6. -/
private abbrev sameShape : quadraticSpec.shape = quadraticSpec.shape := rfl
/-- The quiver map from reflexivity keeps both inverse generators in place for the comparison of
Definition 8.5. -/
private abbrev ρ := PolynomialCandidateCommonShape.quiverOfEq sameShape
/-- Use the quadratic chart points to supply the local laws needed to descend the identity example
in Theorem 8.6. -/
private abbrev law := D.originalPointLocalLaws
/-- Transfer the quadratic path relations along shape equality to form the whole target in Theorem
8.6. -/
private abbrev relations := polynomialCandidateTargetRelations_of_commonShape sameShape D.localDiagram law
/-- Represent the unchanged quadratic theory by the identity interpretation for the endpoint maps of
Definition 8.5. -/
private abbrev a (z : quadraticSpec.shape.Vertex) := Interpretation.identity (quadraticSpec.theory z)
/-- Choose the identity theory isomorphism as the base of the whole quadratic comparison in
Definition 8.5. -/
private abbrev α (z : quadraticSpec.shape.Vertex) : quadraticSpec.theory z ≅ quadraticSpec.theory z :=
  Iso.refl _
/-- The identity interpretation induces the prescribed base arrow for the quadratic comparison in
Definition 8.5. -/
private theorem ha (z : quadraticSpec.shape.Vertex) : Theory.ofInterpretation (a z) = (α z).hom :=
  Theory.ofInterpretation_id _
/-- Cancel identity arrows on the two sides to verify the quadratic generator typing square of
Definition 8.5. -/
private theorem q (e : quadraticSpec.shape.Edge) :
    Theory.ofInterpretation (quadraticSpec.interpretation e) ≫ (α e.2.1).hom =
      (α e.1).hom ≫ Theory.ofInterpretation
        (quadraticSpec.interpretation (PolynomialCandidateGlobalHom.targetEdge ρ e)) := by
  rcases e with ⟨x, y, f⟩
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Use the descended identity morphism to prove primitive preservation at the endpoints in Theorem
8.6. -/
private noncomputable def endpointIdentity (z : quadraticSpec.shape.Vertex) :
    SheafPolynomialEndpointIso (a z) (D.globalModel z) (D.globalModel z) where
  onSort _ := Iso.refl _
  preserves := (SheafPolynomialHom.toIdentityChange (𝟙 (D.globalModel z))).preserves

/-- Use identity composition to check generator squares before extending the comparison to paths in
Theorem 8.6. -/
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

/-- Project the comparison round trip to one vertex to recover identity on fixed marks in Theorem
8.6. -/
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

/-- Use the quadratic block containing both fixed sorts to check global preservation in Definition
8.5. -/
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
