import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentActualPathModel

/-! # Independently given original operations for the actual named-path test -/

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams

/-- When all shared sets are empty, rule out both endpoint sources of a shared frame obligation in
Definition 8.5. -/
private theorem noShared_of_empty {k : Type} [CommRing k] (Q : PolynomialDiagramSpec k)
    (empty : ∀ e, Q.sharedSorts e = ∅)
    (v : Q.shape.Vertex) (s : (Q.signature v).SortType) :
    ¬ IsOriginalSharedSort Q v s := by
  have noMem (e : Q.shape.Edge) (t : (Q.signature e.1).SortType) :
      t ∉ Q.sharedSorts e := by
    rw [empty e]
    exact Set.notMem_empty t
  rintro (⟨p, _⟩ | ⟨p, _⟩)
  · exact noMem p.1.val p.2.val p.2.property
  · exact noMem p.1.val p.2.val p.2.property

/-- Specialize the empty shared sets of the parallel-path example to discharge its vertex frame
obligations in Definition 8.5. -/
private theorem noShared (v : P.shape.Vertex) (s : (P.signature v).SortType) :
    ¬ IsOriginalSharedSort P v s :=
  noShared_of_empty P (fun _ => rfl) v s

/-- Use the empty shared set on each generator to discharge shared commutation in the Definition 8.5
path test. -/
private theorem noSharedEdge (e : P.shape.Edge) (s : (P.signature e.1).SortType) :
    s ∉ P.sharedSorts e :=
  Set.notMem_empty s

/-- Actual original integral vertices and noninvertible generator maps
give an independent diagram before checking its named parallel paths. -/
noncomputable def diagram : IndependentMarkedDiagram P integral where
  model := vertex
  edge := generator
  fixedMark f := Empty.elim (show Empty from f)
  sharedFrame v s h := (noShared v s h).elim
  sharedComm e s h := (noSharedEdge e s h).elim
  parameter p := Empty.elim (show Empty from p)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.ActualPathExample
