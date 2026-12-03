import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedPrimitives
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTargetSquares
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexWords

/-! # Fixed reference arrows represented by words

Definition 8.5 allows a fixed reference arrow to be a composite in the original
indexing diagram. Its coordinates use the state components of that word and
the frames of its two endpoints. Intermediate vertices need no frames.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open MvPolynomial
open PolynomialDiagramSchema
open SHIGURE.SemanticChanges

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

namespace Word
variable {a : Fin V.vertexCount}

/-- Evaluate a word by composing the given natural state maps at the successive sorts. -/
def run (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T] :
    ∀ {b} (p : V.Word a b) (s : V.SortAt a),
      (Fin (V.rank s.val) → T) → Fin (V.rank (p.onSort s).val) → T
  | _, .nil, _, x => x
  | _, .snoc g p, s, x => ((V.component g (p.onSort s)).natural A).run (p.run A s x)

/-- The matrix product in the order of the original word. -/
def matrix (A : SemanticData V.signature R) :
    ∀ {b} (p : V.Word a b) (s : V.SortAt a),
      Matrix (Fin (V.signature.rank (p.onSort s).val)) (Fin (V.signature.rank s.val)) R
  | _, .nil, s => (1 : Matrix (Fin (V.signature.rank s.val)) (Fin (V.signature.rank s.val)) R)
  | _, .snoc g p, s => ((V.component g (p.onSort s)).natural A).matrix * p.matrix A s

/-- Matrix multiplication evaluates the original successive natural maps on every algebra. -/
theorem run_eq_mulVec (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T]
    {b} (p : V.Word a b) (s : V.SortAt a) (x : Fin (V.rank s.val) → T) :
    p.run A s x = ((p.matrix A s).map (algebraMap R T)).mulVec x := by
  induction p with
  | nil =>
    change x = ((1 : Matrix (Fin (V.signature.rank s.val)) (Fin (V.signature.rank s.val)) R).map
      (algebraMap R T)).mulVec x
    rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
  | snoc g p ih =>
    let e := (V.component g (p.onSort s)).natural A
    change e.run (p.run A s x) = ((e.matrix * p.matrix A s).map (algebraMap R T)).mulVec x
    rw [e.run_eq_mulVec, ih, Matrix.map_mul, Matrix.mulVec_mulVec]

/-- Every ambient comparison commutes with each original word on all test algebras. -/
theorem comm {A B : SemanticData V.signature R} (g : SemanticComparison A B)
    {T : Type u} [CommRing T] [Algebra R T] {b} (p : V.Word a b) (s : V.SortAt a)
    (x : Fin (V.rank s.val) → T) :
    g.onCarrier (p.onSort s).val (p.run A s x) = p.run B s (g.onCarrier s.val x) := by
  induction p with
  | nil => rfl
  | snoc e p ih =>
    exact ((V.component e (p.onSort s)).comm g (p.run A s x)).trans
      (congrArg ((V.component e (p.onSort s)).natural B).run ih)

/-- Substitute the variable entries of the same state components into a coordinate row. -/
def rowTerm {n : ℕ} :
    ∀ {b} (p : V.Word a b) (s : V.SortAt a),
      (Fin (V.rank s.val) → V.signature.CoordinateTerm k n) →
        Fin (V.rank (p.onSort s).val) → V.signature.CoordinateTerm k n
  | _, .nil, _, x => x
  | _, .snoc g p, s, x => (V.component g (p.onSort s)).term (p.rowTerm s x)

/-- The coordinate expression for a word evaluates as its natural composite. -/
theorem rowTerm_eval (A : SemanticData V.signature R) (c : k →+* R)
    {T : Type u} [CommRing T] [Algebra R T] {n : ℕ} (x : Fin n → T)
    {b} (p : V.Word a b) (s : V.SortAt a)
    (y : Fin (V.rank s.val) → V.signature.CoordinateTerm k n) :
    (fun j => A.eval c x (p.rowTerm s y j)) = p.run A s (fun i => A.eval c x (y i)) := by
  induction p with
  | nil => rfl
  | snoc g p ih =>
    funext j
    let e := V.component g (p.onSort s)
    change A.eval c x (e.term (p.rowTerm s y) j) =
      (e.natural A).run (p.run A s (fun i => A.eval c x (y i))) j
    exact (e.term_eval c A x (p.rowTerm s y) j).trans
      (congrArg (fun z => (e.natural A).run z j) ih)

end Word

/-- An arrow of the fixed subdiagram is named by its original ambient word.
The endpoint proofs select reference frames already supplied by the fixed vertices. -/
structure FixedPath (V : VertexSignatures) where
  source : V.FixedVertex
  target : V.FixedVertex
  word : V.Word source.val target.val

/-- Finite generating arrows of the fixed subdiagram, each with reference
matrix entries at every source sort. One-letter generators are also available
through the original reference-arrow interface. -/
structure FixedPaths (V : VertexSignatures) (k : Type u) where
  count : ℕ
  path : Fin count → V.FixedPath
  reference : ∀ i (s : V.SortAt (path i).source.val),
    Matrix (Fin (V.signature.rank ((path i).word.onSort s).val)) (Fin (V.signature.rank s.val)) k

namespace FixedPaths

/-- The original input with no additional fixed paths. -/
def empty (V : VertexSignatures) (k : Type u) : FixedPaths V k :=
  ⟨0, Fin.elim0, fun i => i.elim0⟩

variable (F : FixedPaths V k)

/-- One natural square per retained arrow and source sort, with no frames for internal vertices. -/
def NaturalSquare (c : k →+* R) (A : SemanticData V.signature R)
    (i : Fin F.count) (s : V.SortAt (F.path i).source.val) : Prop :=
  let p := F.path i
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank s.val) → T),
    ((V.frame p.target (p.word.onSort s)).natural A).run (p.word.run A s x) =
      (NaturalLinearMap.ofMatrix ((F.reference i s).map c)).run
        (((V.frame p.source s).natural A).run x)

/-- The independent natural square is exactly the square of the endpoint frame
matrices, the original word product and the given reference matrix. -/
theorem naturalSquare_iff_matrix (c : k →+* R) (A : SemanticData V.signature R)
    (i : Fin F.count) (s : V.SortAt (F.path i).source.val) :
    F.NaturalSquare c A i s ↔
      (V.frame (F.path i).target ((F.path i).word.onSort s)).matrix A.coefficients *
        (F.path i).word.matrix A s =
      (F.reference i s).map c * (V.frame (F.path i).source s).matrix A.coefficients := by
  let p := F.path i
  let l := V.frame p.target (p.word.onSort s)
  let r := V.frame p.source s
  have left (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank s.val) → T) :
      (l.natural A).run (p.word.run A s x) =
        ((l.matrix A.coefficients * p.word.matrix A s).map (algebraMap R T)).mulVec x := by
    rw [(l.natural A).run_eq_mulVec, FrameAt.natural_matrix, Word.run_eq_mulVec,
      Matrix.map_mul, Matrix.mulVec_mulVec]
  have right (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank s.val) → T) :
      (NaturalLinearMap.ofMatrix ((F.reference i s).map c)).run ((r.natural A).run x) =
        (((F.reference i s).map c * r.matrix A.coefficients).map (algebraMap R T)).mulVec x := by
    rw [(r.natural A).run_eq_mulVec, FrameAt.natural_matrix, Matrix.map_mul]
    change (((F.reference i s).map c).map (algebraMap R T)).mulVec
      (((r.matrix A.coefficients).map (algebraMap R T)).mulVec x) = _
    exact Matrix.mulVec_mulVec x (((F.reference i s).map c).map (algebraMap R T))
      ((r.matrix A.coefficients).map (algebraMap R T))
  constructor
  · intro h
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    have square : (l.natural A).run (p.word.run A s x) =
        (NaturalLinearMap.ofMatrix ((F.reference i s).map c)).run ((r.natural A).run x) := h R x
    rw [left, right] at square
    exact square
  · intro h T _ _ x
    rw [left, right, show l.matrix A.coefficients * p.word.matrix A s =
      (F.reference i s).map c * r.matrix A.coefficients from h]

/-- The comparison maps and the endpoint frames transport a fixed word square. -/
theorem naturalSquare_of_comparison (c : k →+* R) {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (i : Fin F.count) (s : V.SortAt (F.path i).source.val)
    (h : F.NaturalSquare c A i s) : F.NaturalSquare c B i s := by
  intro T _ _ x
  let p := F.path i
  let l := V.frame p.target (p.word.onSort s)
  let r := V.frame p.source s
  change (l.natural B).run (p.word.run B s x) =
    (NaturalLinearMap.ofMatrix ((F.reference i s).map c)).run ((r.natural B).run x)
  have square := h T (g.symm.onCarrier s.val x)
  change (l.natural A).run (p.word.run A s (g.symm.onCarrier s.val x)) =
    (NaturalLinearMap.ofMatrix ((F.reference i s).map c)).run
      ((r.natural A).run (g.symm.onCarrier s.val x)) at square
  rw [← p.word.comm g.symm s x, l.natural_comm g.symm, r.natural_comm g.symm] at square
  exact square

/-- Output coordinate rows indexed by the original arrows and all their source sorts. -/
abbrev RowIndex := Σ i : Fin F.count, Σ s : V.SortAt (F.path i).source.val,
  Fin (V.rank ((F.path i).word.onSort s).val)

/-- Apply an input-coordinate linear form at the source frame. -/
private def referencePolynomial (i : Fin F.count) (s : V.SortAt (F.path i).source.val)
    (j : Fin (V.rank ((F.path i).word.onSort s).val)) : MvPolynomial (Fin (V.rank s.val)) k :=
  ∑ l, C (F.reference i s j l) * X l

/-- The written reference row evaluates as the corresponding matrix coordinate. -/
private theorem reference_eval (c : k →+* R) (i : Fin F.count) (s : V.SortAt (F.path i).source.val)
    (j : Fin (V.rank ((F.path i).word.onSort s).val))
    {T : Type u} [CommRing T] [Algebra R T] (x : Fin (V.rank s.val) → T) :
    aeval x (MvPolynomial.map c (F.referencePolynomial i s j)) =
      (NaturalLinearMap.ofMatrix ((F.reference i s).map c)).run x j := by
  change aeval x (MvPolynomial.map c (F.referencePolynomial i s j)) =
    (((F.reference i s).map c).map (algebraMap R T)).mulVec x j
  simp only [referencePolynomial, map_sum, map_mul, MvPolynomial.map_X,
    MvPolynomial.aeval_X, Matrix.mulVec, dotProduct, Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro l hl
  exact congrArg (fun z : T => z * x l)
    ((congrArg (MvPolynomial.aeval x)
      (MvPolynomial.map_C (σ := Fin (V.rank s.val)) c (F.reference i s j l))).trans
      (MvPolynomial.aeval_C (σ := Fin (V.rank s.val)) x _))

/-- The left row composes the original word and then the target frame. The
right row multiplies the source frame by the written reference matrix. -/
def row (z : F.RowIndex) : ScalarEquation V.signature k :=
  let ⟨i, s, j⟩ := z
  let p := F.path i
  ⟨V.rank s.val, (V.frame p.target (p.word.onSort s)).term (p.word.rowTerm s .variable) j,
    substituteScalar ((V.frame p.source s).term .variable)
      (PolynomialExpression.encode (F.referencePolynomial i s j))⟩

/-- Each coordinate residual tests the corresponding natural square coordinate. -/
private theorem row_iff (c : k →+* R) (A : SemanticData V.signature R)
    (i : Fin F.count) (s : V.SortAt (F.path i).source.val)
    (j : Fin (V.rank ((F.path i).word.onSort s).val))
    (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank s.val) → T) :
    (A.eval c x (F.row ⟨i, s, j⟩).lhs = A.eval c x (F.row ⟨i, s, j⟩).rhs) ↔
      ((V.frame (F.path i).target ((F.path i).word.onSort s)).natural A).run
        ((F.path i).word.run A s x) j =
      (NaturalLinearMap.ofMatrix ((F.reference i s).map c)).run
        (((V.frame (F.path i).source s).natural A).run x) j := by
  simp only [row, FrameAt.term_eval, substituteScalar_eval,
    PolynomialExpression.normalize_encode, SemanticData.eval]
  have word := (F.path i).word.rowTerm_eval A c x s
    (DiagramSignature.CoordinateTerm.variable (D := V.signature) (k := k))
  have lhs := congrArg (fun y =>
    ((V.frame (F.path i).target ((F.path i).word.onSort s)).natural A).run y j) word
  have rhs := F.reference_eval c i s j (((V.frame (F.path i).source s).natural A).run x)
  exact ⟨fun h => lhs.symm.trans (h.trans rhs), fun h => lhs.trans (h.trans rhs.symm)⟩

/-- The generated structural rows characterize the actual fixed path squares. -/
theorem rows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ z, (F.row z).Holds c A) ↔ ∀ i s, F.NaturalSquare c A i s := by
  constructor
  · intro h i s T _ _ x
    funext j
    exact (F.row_iff c A i s j T x).mp (h ⟨i, s, j⟩ T x)
  · rintro h ⟨i, s, j⟩ T _ _ x
    exact (F.row_iff c A i s j T x).mpr (congrFun (h i s T x) j)

end FixedPaths
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
