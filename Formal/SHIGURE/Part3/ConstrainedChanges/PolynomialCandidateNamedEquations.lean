import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedTermBridge
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies

/-! # Literal named polynomial equations and their generated residuals

A declared equation retains its original type and both typed terms. The
coefficient compiler assigns independent coordinates to all inputs, including
the scalar variables and the zero-rank vector variables. Its residual test
is equivalent to the actual SHIGURE Law at every coefficient algebra.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE PolynomialDiagramSchema

variable {V : VertexSignatures} {k : Type u} [CommRing k]
variable (C : V.ChartDeclarations) (N : V.NativeSource k) (v : Fin V.vertexCount)

/-- A literal named equality Law over its original ordered typed inputs.
No normalization changes the terms or Law presented to an interpretation. -/
structure NamedEquation where
  inputCount : ℕ
  input : Fin inputCount → V.PartISort v
  output : V.PartISort v
  lhs : SHIGURE.Term (namedSignature C N v) (finContext input) output
  rhs : SHIGURE.Term (namedSignature C N v) (finContext input) output

variable {C N v}

/-- The exact named Law supplied to the logical theory. -/
def NamedEquation.law (e : NamedEquation C N v) : SHIGURE.Law (namedSignature C N v) :=
  SHIGURE.Law.equality e.lhs e.rhs

private def coordinateCount : V.PartISort v → ℕ
  | none => 1
  | some s => V.rank s.down.val

private def notationInput {n : ℕ} (s : V.PartISort v) :
    (Fin (coordinateCount s) → V.signature.CoordinateTerm k n) →
      PartICoordinateInput (v := v) k n s :=
  match s with
  | none => fun x => x (0 : Fin 1)
  | some _ => id

private def notationComponent {n : ℕ} (s : V.PartISort v)
    (t : PartICoordinateInput (v := v) k n s) :
    Fin (coordinateCount s) → V.signature.CoordinateTerm k n :=
  match s, t with
  | none, t => fun _ => t
  | some _, t => t

private def carrierInput {T : Type u} (s : V.PartISort v) :
    (Fin (coordinateCount s) → T) → V.partICarrier v T s :=
  match s with
  | none => fun x => x (0 : Fin 1)
  | some _ => id

private def carrierComponent {T : Type u} (s : V.PartISort v)
    (x : V.partICarrier v T s) : Fin (coordinateCount s) → T :=
  match s, x with
  | none, x => fun _ => x
  | some _, x => x

private theorem carrierInput_component {T : Type u} (s : V.PartISort v) (x : V.partICarrier v T s) :
    carrierInput s (carrierComponent s x) = x := by
  cases s <;> rfl

private theorem carrierComponent_injective {T : Type u} (s : V.PartISort v) :
    Function.Injective (carrierComponent (T := T) s) := fun x y same =>
  (carrierInput_component s x).symm.trans ((congrArg (carrierInput s) same).trans (carrierInput_component s y))

namespace NamedEquation

variable (e : NamedEquation C N v)

private abbrev InputCoordinate := Σ i : Fin e.inputCount, Fin (coordinateCount (e.input i))
private abbrev coordinateOrder :=
  Fintype.equivFin e.InputCoordinate

private def writtenInputs :
    Assignment (PartICoordinateInput (v := v) k (Fintype.card e.InputCoordinate)) (finContext e.input) :=
  finAssignment e.input
    (fun i => notationInput (e.input i) (fun j => .variable (e.coordinateOrder ⟨i,j⟩)))

/-- Original output coordinates, with a singleton for a coefficient result. -/
abbrev OutputCoordinate := Fin (coordinateCount e.output)

/-- Write one residual for each coordinate of the original result sort.
The scalar result has one coordinate and a zero-rank result has none. -/
def row (j : e.OutputCoordinate) : ScalarEquation V.signature k :=
  ⟨_, notationComponent e.output (buildNamedTerm e.lhs e.writtenInputs) j,
    notationComponent e.output (buildNamedTerm e.rhs e.writtenInputs) j⟩

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

private def actualInputs (x : Fin (Fintype.card e.InputCoordinate) → T) :
    Assignment (V.partICarrier v T) (finContext e.input) :=
  finAssignment e.input (fun i => carrierInput (e.input i) (fun j => x (e.coordinateOrder ⟨i,j⟩)))

private theorem notationInput_eval (c : k →+* R) (A : SemanticData V.signature R)
    {n : ℕ} (x : Fin n → T) (s : V.PartISort v) (inputIndex : Fin (coordinateCount s) → Fin n) :
    evalPartICoordinateInput c A x s
      (notationInput s (fun j => .variable (inputIndex j))) =
      carrierInput s (fun j => x (inputIndex j)) := by
  cases s <;> rfl

private theorem writesInputs (c : k →+* R) (A : SemanticData V.signature R)
    (x : Fin (Fintype.card e.InputCoordinate) → T) :
    e.writtenInputs.map (evalPartICoordinateInput c A x) = e.actualInputs x := by
  apply (finAssignmentEquiv e.input).symm.injective
  funext i
  change evalPartICoordinateInput c A x (e.input i) (e.writtenInputs (finVar e.input i)) =
    e.actualInputs x (finVar e.input i)
  unfold writtenInputs actualInputs
  rw [finAssignment_finVar, finAssignment_finVar]
  exact notationInput_eval c A x (e.input i) (fun j => e.coordinateOrder ⟨i,j⟩)

omit [CommRing T] in
private theorem actualInputs_surjective :
    Function.Surjective (e.actualInputs (T := T)) := by
  intro a
  let x j :=
    let i := e.coordinateOrder.symm j
    carrierComponent (e.input i.1) (a (finVar e.input i.1)) i.2
  refine ⟨x, ?_⟩
  apply (finAssignmentEquiv e.input).symm.injective
  funext i
  change (e.actualInputs x) (finVar e.input i) = a (finVar e.input i)
  unfold actualInputs
  rw [finAssignment_finVar]
  have point (j : Fin (coordinateCount (e.input i))) :
      x (e.coordinateOrder ⟨i,j⟩) = carrierComponent (e.input i) (a (finVar e.input i)) j :=
    congrArg (fun a' : e.InputCoordinate => carrierComponent (e.input a'.1) (a (finVar e.input a'.1)) a'.2)
      (e.coordinateOrder.symm_apply_apply ⟨i,j⟩)
  rw [funext point, carrierInput_component]

private theorem notationComponent_eval (c : k →+* R) (A : SemanticData V.signature R)
    {n : ℕ} (x : Fin n → T) (s : V.PartISort v)
    (t : PartICoordinateInput (v := v) k n s) (j : Fin (coordinateCount s)) :
    A.eval c x (notationComponent s t j) =
      carrierComponent s (evalPartICoordinateInput c A x s t) j := by
  cases s <;> rfl

private theorem row_input_value (c : k →+* R) (A : SemanticData V.signature R)
    (j : Fin (coordinateCount e.output)) (x : Fin (Fintype.card e.InputCoordinate) → T) :
    (A.eval c x (e.row j).lhs = A.eval c x (e.row j).rhs) ↔
      carrierComponent e.output (e.lhs.totalValue (namedStructure C N c A) (e.actualInputs x)) j =
      carrierComponent e.output (e.rhs.totalValue (namedStructure C N c A) (e.actualInputs x)) j := by
  simp only [row, notationComponent_eval, eval_buildNamedTerm, e.writesInputs]

/-- The coefficient rows are equivalent to the exact named Law over every
test algebra. All type-correct assignments occur in the coefficient proof. -/
theorem rows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ j, (e.row j).Holds c A) ↔
      ∀ (T : Type u) [CommRing T] [Algebra R T], e.law.Holds (namedStructure (T := T) C N c A) := by
  constructor
  · intro h T _ _
    rw [law, SHIGURE.Law.holds_equality_totalValue_iff]
    intro a
    obtain ⟨x, rfl⟩ := e.actualInputs_surjective a
    apply carrierComponent_injective e.output
    funext j
    exact (e.row_input_value c A j x).mp (h j T x)
  · intro h j T _ _ x
    have namedLaw := h T
    rw [law, SHIGURE.Law.holds_equality_totalValue_iff] at namedLaw
    exact (e.row_input_value c A j x).mpr
      (congrArg (fun value => carrierComponent e.output value j) (namedLaw (e.actualInputs x)))

end NamedEquation

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
