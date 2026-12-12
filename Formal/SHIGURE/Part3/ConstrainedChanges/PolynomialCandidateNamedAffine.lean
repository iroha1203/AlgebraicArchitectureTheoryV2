import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSelectedSheafVertex
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationFramedDegree

/-! # Affine extraction at a retained vertex of Theorem 8.6

## Implementation notes

The selected vertex has the retained equation theory. The name-only
interpretation reads the same primitives with an empty source law set.
Comparing the underlying natural structures allows both presentations
to use the framed extraction theorem of Proposition 7.9. The selected
vertex keeps its own proof of all retained laws.
-/

universe u

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open AlgebraicGeometry CategoryTheory PolynomialRealizations DeclarationContext
  SemanticChanges.CompletionCandidates RealizationFamilies

attribute [local instance] FixedShared.emptyTheoryRelIsEmpty FixedShared.emptyTheoryPartialIsEmpty

variable {R : Type u} [CommRing R]

/-- API for Theorem 8.6, step 5. On each algebra of Definition 8.5
the named pullback of the total polynomial vocabulary evaluates to
the original reduct of Construction 7.5. Lemma 8.4 thus identifies
the natural operations, including the quantities. -/
private theorem namedNatural {K : Signature.{u}} {T : Theory.{u}}
    [IsEmpty K.Rel] [IsEmpty K.Partial] [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    (names : SignatureNames K T.signature) {rank : T.signature.SortType → ℕ}
    (M : NaturalModel R T rank) :
    (M.interpretationPullback (names.toInterpretation (T := T))).val =
      M.val.restrict names := by
  apply NaturalStructure.eq_of_toStructure_eq
  intro S _ _
  exact (M.interpretationStructure_toStructure (names.toInterpretation (T := T)) S).trans
    ((names.toInterpretation_pullback_obj_restrict (M.evaluate S)).trans
      (M.val.toStructure_restrict names S).symm)

/-- Theorem 8.6, step 5. On an affine chart of the locally free family
of Definition 8.5, choose a frame of each ambient carrier as in
Proposition 7.9. Extracting the selected vertex in these same frames
recovers the full named restriction of its natural structure. -/
theorem namedAffine {k : Type u} [CommRing k] (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))
    {v : P.shape.Vertex}
    (A : SheafPolynomialModel (Spec (.of R)) (P.theory v) (P.rank v) (P.degree v).toSheaf)
    (frame : ∀ s, Marked.freeModuleSheaf (Spec (.of R)) (P.rank v s) ≅ A.str.carrier s) :
    (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := equationTheory (selectedEquation (U v)))
      (rank := P.rank v ∘ Subtype.val) ((P.degree v).restrict (Selected.names (U v)))
      (selectedSheafVertex P U A) (fun s => frame s.val)).val =
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory v) (rank := P.rank v)
        (P.degree v) A frame).val.restrict
        (Selected.names (U v)) := by
  let names := Selected.names (U v)
  let i := names.toInterpretation (T := P.theory v)
  let B := LocallyFreePolynomialModels.ofBounded A
  let d := (P.degree v).restrict names
  have fits := (B.interpretationPullback_hasDegreeBounds_iff i d.toSheaf).mp
    (namedDegree (T := P.theory v) names B (P.degree v) A.bounded)
  have extracted := B.toSpecNaturalModel_boundedInterpretationPullback i d
    (P.degree v) A.bounded fits frame
  exact (congrArg Subtype.val extracted).trans
    (namedNatural (T := P.theory v) names
      (SheafPolynomialModel.toSpecNaturalModel (R := R) (T := P.theory v) (rank := P.rank v)
        (P.degree v) A frame))

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
