import Formal.SHIGURE.Part1.PositiveLogic
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexWords

/-! # The fixed theory action of the original indexing category

A finite written relation is a relation between the composites of the
specified genuine interpretations. Its proof is the mutual derivability
used in Part I to identify interpretations. The same words also have
separate state equations on the candidate's carriers.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open CategoryTheory

variable {V : VertexSignatures} (T : Fin V.vertexCount → SHIGURE.Theory.{u})
  (onGenerator : ∀ g : Fin V.generatorCount, SHIGURE.Interpretation (T (V.source g)) (T (V.target g)))

/-- Compose the original interpretations, retaining their actual substitution and derivations. -/
def composeInterpretation (T : Fin V.vertexCount → SHIGURE.Theory.{u})
    (onGenerator : ∀ g : Fin V.generatorCount,
      SHIGURE.Interpretation (T (V.source g)) (T (V.target g))) {a : Fin V.vertexCount} :
    ∀ {b}, V.Word a b → SHIGURE.Interpretation (T a) (T b)
  | _, .nil => SHIGURE.Interpretation.identity _
  | _, .snoc g p => (onGenerator g).comp (composeInterpretation T onGenerator p)

/-- The written relations of the fixed theory diagram are the actual mutual derivabilities in Part I. -/
def RespectsTheoryRelations {q : ℕ} (relations : Fin q → Relation V) : Prop :=
  ∀ i, (composeInterpretation T onGenerator (relations i).lhs).Equivalent
    (composeInterpretation T onGenerator (relations i).rhs)

/-- Evaluate each original generator in the quotient category of theories. -/
def theoryEdges : IndexVertex V ⥤q SHIGURE.Theory.{u} where
  obj a := T a.val
  map e := match e with | .named g => SHIGURE.Theory.ofInterpretation (onGenerator g)

/-- Free path evaluation reads the same written composite of interpretations. -/
theorem theoryPath_map {a b : Fin V.vertexCount} (p : V.Word a b) :
    (Paths.lift (theoryEdges T onGenerator)).map p.indexPath =
      SHIGURE.Theory.ofInterpretation (composeInterpretation T onGenerator p) := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    rw [Word.indexPath, Paths.lift_cons, ih]
    all_goals rfl

/-- The input relation obligation is exactly equality of the two theory arrows in the free diagram. -/
theorem respectsTheoryRelations_iff {q : ℕ} (relations : Fin q → Relation V) :
    RespectsTheoryRelations T onGenerator relations ↔
      ∀ (a b : Paths (IndexVertex V)) (p q : a ⟶ b), IndexRel relations p q →
        (Paths.lift (theoryEdges T onGenerator)).map p = (Paths.lift (theoryEdges T onGenerator)).map q := by
  constructor
  · intro h a b p q relation
    cases relation with
    | written i =>
      rw [theoryPath_map, theoryPath_map]
      exact (SHIGURE.Theory.ofInterpretation_eq_iff _ _).mpr (h i)
  · intro h i
    apply (SHIGURE.Theory.ofInterpretation_eq_iff _ _).mp
    have square := h _ _ _ _ (IndexRel.written (relations := relations) i)
    rw [theoryPath_map, theoryPath_map] at square
    exact square

/-- Descend the original theory action to the category presented by the finite input. -/
def theoryDiagram {q : ℕ} (relations : Fin q → Relation V)
    (h : RespectsTheoryRelations T onGenerator relations) :
    IndexCategory relations ⥤ SHIGURE.Theory.{u} :=
  CategoryTheory.Quotient.lift (IndexRel relations) (Paths.lift (theoryEdges T onGenerator))
    ((respectsTheoryRelations_iff T onGenerator relations).mp h)

/-- On a quotient word the theory diagram reads its actual composite representative. -/
theorem theoryDiagram_map_word {q : ℕ} (relations : Fin q → Relation V)
    (h : RespectsTheoryRelations T onGenerator relations) {a b : Fin V.vertexCount}
    (p : V.Word a b) :
    (theoryDiagram T onGenerator relations h).map
      ((CategoryTheory.Quotient.functor (IndexRel relations)).map p.indexPath) =
      SHIGURE.Theory.ofInterpretation (composeInterpretation T onGenerator p) :=
  theoryPath_map T onGenerator p

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
