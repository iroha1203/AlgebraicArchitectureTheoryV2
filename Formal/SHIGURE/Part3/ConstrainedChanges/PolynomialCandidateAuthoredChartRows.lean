import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredCharts

/-! # Residuals for authored coordinate operations

Readout sends a vector to a coefficient, whose state is the identity.
Assembly sends its scalar arguments to a vector, so the state acts on
the assembled tuple. Both residuals substitute the actual state matrix
and the original replacement term into the same polynomial compiler.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.AuthoredCharts

open SHIGURE PolynomialDiagramSchema

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable (C : V.AuthoredCharts k)

private def readTerm (i : C.ReadIndex) :
    V.signature.CoordinateTerm k (V.rank i.2.1.val.val) :=
  buildPartITerm (C.read i.1 i.2.1 i.2.2.val i.2.2.property) (.cons
    ((V.component i.1 i.2.1.val).term (fun j => .variable j)) .empty)

private abbrev assembleContext (i : C.AssembleIndex) :
    Fin (V.rank i.2.val.val.val) → V.PartISort (V.target i.1) :=
  fun _ => none

private def assembleTerm (i : C.AssembleIndex) :
    Fin (V.rank (V.onSort i.1 i.2.val.val).val) →
      V.signature.CoordinateTerm k (V.rank i.2.val.val.val) :=
  buildPartITerm (C.assemble i.1 i.2.val i.2.property)
    (finAssignment (C.assembleContext i) (fun j => .variable j))

/-- Rows of original nonshared chart operations occur in the same
coordinate language as primitive preservation. -/
def row : C.RowIndex → ScalarEquation V.signature k
  | .inl i => ⟨_, .variable i.2.2.val, C.readTerm i⟩
  | .inr ⟨i, j⟩ => ⟨_, (V.component i.1 i.2.val.val).term (fun l => .variable l) j,
      C.assembleTerm i j⟩

/-- The independent preservation equation for an authored readout. -/
def ReadSquare (c : k →+* R) (A : SemanticData V.signature R) (i : C.ReadIndex) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank i.2.1.val.val) → T),
    x i.2.2.val =
      (C.read i.1 i.2.1 i.2.2.val i.2.2.property).totalValue (partIStructure c A)
        (.cons (((V.component i.1 i.2.1.val).natural A).run x) .empty)

/-- The independent preservation equation for an authored assembly. -/
def AssembleSquare (c : k →+* R) (A : SemanticData V.signature R) (i : C.AssembleIndex) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank i.2.val.val.val) → T),
    ((V.component i.1 i.2.val.val).natural A).run x =
      (C.assemble i.1 i.2.val i.2.property).totalValue (partIStructure c A)
        (finAssignment (C.assembleContext i) x)

/-- All original authored chart equations on the same actual candidate. -/
def Holds (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  (∀ i, C.ReadSquare c A i) ∧ ∀ i, C.AssembleSquare c A i

private theorem eval_readTerm (c : k →+* R) (A : SemanticData V.signature R)
    {T : Type u} [CommRing T] [Algebra R T] (i : C.ReadIndex) (x : Fin (V.rank i.2.1.val.val) → T) :
    A.eval c x (C.readTerm i) =
      (C.read i.1 i.2.1 i.2.2.val i.2.2.property).totalValue (partIStructure c A)
        (.cons (((V.component i.1 i.2.1.val).natural A).run x) .empty) := by
  let H := V.component i.1 i.2.1.val
  let inp := H.term (k := k) (fun j => .variable j)
  have inputEval : evalPartICoordinateInput c A x (V.vectorSort _ (V.onSort i.1 i.2.1.val)) inp =
      (H.natural A).run x := by
    funext j
    exact H.term_eval c A x (fun l => .variable l) j
  exact (eval_buildPartITerm c A x (C.read i.1 i.2.1 i.2.2.val i.2.2.property) (.cons inp .empty)).trans
    (congrArg (fun e => (C.read i.1 i.2.1 i.2.2.val i.2.2.property).totalValue (partIStructure c A) e)
      (by rw [Assignment.map_cons, Assignment.map_empty, inputEval]))

private theorem eval_assembleTerm (c : k →+* R) (A : SemanticData V.signature R)
    {T : Type u} [CommRing T] [Algebra R T] (i : C.AssembleIndex)
    (x : Fin (V.rank i.2.val.val.val) → T) (j : Fin (V.rank (V.onSort i.1 i.2.val.val).val)) :
    A.eval c x (C.assembleTerm i j) =
      (C.assemble i.1 i.2.val i.2.property).totalValue (partIStructure c A)
        (finAssignment (C.assembleContext i) x) j := by
  let Γ := C.assembleContext i
  let input : Assignment (PartICoordinateInput k (V.rank i.2.val.val.val)) (finContext Γ) :=
    finAssignment Γ (fun z => .variable z)
  let value := input.map (evalPartICoordinateInput c A x)
  have inputEval : value = finAssignment Γ x := by
    calc
      value = finAssignment Γ (fun i => value (finVar Γ i)) := (finAssignment_extract Γ value).symm
      _ = finAssignment Γ x := by
        apply congrArg (finAssignment Γ)
        funext l
        change evalPartICoordinateInput c A x (Γ l) (input (finVar Γ l)) = x l
        rw [show input (finVar Γ l) = .variable l from finAssignment_finVar Γ _ l]
        rfl
  have compiled := eval_buildPartITerm c A x (C.assemble i.1 i.2.val i.2.property) input
  change evalPartICoordinateInput c A x _ (buildPartITerm (C.assemble i.1 i.2.val i.2.property) input) =
    (C.assemble i.1 i.2.val i.2.property).totalValue (partIStructure c A) value at compiled
  rw [inputEval] at compiled
  exact congrFun compiled j

/-- Testing every generated chart row is equivalent to both independent
preservation conditions on all test algebras and every input. -/
theorem rows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ a, (C.row a).Holds c A) ↔ C.Holds c A := by
  have read (i : C.ReadIndex) (T : Type u) [CommRing T] [Algebra R T]
      (x : Fin (V.rank i.2.1.val.val) → T) :
      (A.eval c x (C.row (.inl i)).lhs = A.eval c x (C.row (.inl i)).rhs) ↔
        x i.2.2.val =
          (C.read i.1 i.2.1 i.2.2.val i.2.2.property).totalValue (partIStructure c A)
            (.cons (((V.component i.1 i.2.1.val).natural A).run x) .empty) := by
    change x i.2.2.val = A.eval c x (C.readTerm i) ↔ _
    rw [C.eval_readTerm c A i x]
  have assemble (i : C.AssembleIndex) (j : Fin (V.rank (V.onSort i.1 i.2.val.val).val))
      (T : Type u) [CommRing T] [Algebra R T] (x : Fin (V.rank i.2.val.val.val) → T) :
      (A.eval c x (C.row (.inr ⟨i, j⟩)).lhs = A.eval c x (C.row (.inr ⟨i, j⟩)).rhs) ↔
        ((V.component i.1 i.2.val.val).natural A).run x j =
          (C.assemble i.1 i.2.val i.2.property).totalValue (partIStructure c A)
            (finAssignment (C.assembleContext i) x) j := by
    change A.eval c x ((V.component i.1 i.2.val.val).term (fun l => .variable l) j) =
      A.eval c x (C.assembleTerm i j) ↔ _
    rw [ComponentAt.term_eval, C.eval_assembleTerm c A i x j]
    all_goals rfl
  constructor
  · intro h
    refine ⟨fun i T _ _ x => (read i T x).mp (h (.inl i) T x), ?_⟩
    intro i T _ _ x
    exact funext fun j => (assemble i j T x).mp (h (.inr ⟨i, j⟩) T x)
  · rintro ⟨readHolds, assembleHolds⟩ (i | ⟨i, j⟩) T _ _ x
    · exact (read i T x).mpr (readHolds i T x)
    · exact (assemble i j T x).mpr (congrFun (assembleHolds i T x) j)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.AuthoredCharts
