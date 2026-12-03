import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalWordPreservation

/-! # The complete original word action on the presented index -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted

open SHIGURE CategoryTheory

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable {L : WithAuthoredCharts V k} (I : L.Interpreted)

/-- The genuine canonical interpretations descend along the original finite
relation presentation. -/
def originalTheoryDiagram : IndexCategory L.base.relation ⥤ SHIGURE.Theory.{u} :=
  theoryDiagram L.base.partILocalTheory
    (fun g => L.generatorInterpretation g (I.lawCharts g) (I.derivations g))
    L.base.relation I.theoryRelations

/-- The quotient arrow of a word is precisely the interpretation used by the
actual word's primitive preservation map. -/
theorem originalTheoryDiagram_word {a b : Fin V.vertexCount} (p : V.Word a b) :
    I.originalTheoryDiagram.map
      ((CategoryTheory.Quotient.functor (IndexRel L.base.relation)).map p.indexPath) =
        SHIGURE.Theory.ofInterpretation (I.wordInterpretation p) :=
  theoryDiagram_map_word _ _ _ I.theoryRelations p

/-- The complete candidate has the same original indexing relations on
its actual states and on the genuine composed interpretations. -/
def actualIndexDiagram (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c))
    (S : Type u) [CommRing S] [Algebra R S] :
    IndexCategory L.base.relation ⥤ SHIGURE.Theory.{u} × Type u :=
  I.originalTheoryDiagram.prod' (L.base.originalStateDiagram c
    (L.baseCandidate c ((PolynomialRules.actualEvaluation L.presentation c).obj x)) S)

/-- Identified words act by the same actual model pullback functor. -/
theorem pullback_eq_of_quotient_word {a b : Fin V.vertexCount} (p q : V.Word a b)
    (same : (CategoryTheory.Quotient.functor (IndexRel L.base.relation)).map p.indexPath =
      (CategoryTheory.Quotient.functor (IndexRel L.base.relation)).map q.indexPath) :
    (I.wordInterpretation p).pullback = (I.wordInterpretation q).pullback := by
  have equal : SHIGURE.Theory.ofInterpretation (I.wordInterpretation p) =
      SHIGURE.Theory.ofInterpretation (I.wordInterpretation q) :=
    (I.originalTheoryDiagram_word p).symm.trans
      ((congrArg (fun f => I.originalTheoryDiagram.map f) same).trans (I.originalTheoryDiagram_word q))
  exact Interpretation.pullback_eq_of_equivalent ((SHIGURE.Theory.ofInterpretation_eq_iff _ _).mp equal)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts.Interpreted
