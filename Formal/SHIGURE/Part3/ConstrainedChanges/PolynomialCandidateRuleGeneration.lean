import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRuleData

/-! # Building rule candidates from original polynomial expressions

These constructors provide closed rule expressions and derivations under
`RuleEvaluates`. Their domains are established from the coefficient equations
of a normalized candidate. In particular every independent admissible semantic
record has an actual closed expression evaluating to it.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules

open CategoryTheory

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable (P : Presentation D k) (c : k →+* R)

/-- An actual expression and its bottom-up derivation at the stated value. -/
abbrev Written {i : Kind D} (x : Value P c i) :=
  {e : RuleExpr (data P c) i // RuleEvaluates e x}

/-- Apply one of the original finite-arity rules to evaluated child expressions.
The final result is the value of the specified interpretation. -/
def application (r : Symbol D) (p : Param P R r) (x : ∀ i, Value P c (inputKind r i))
    (children : ∀ i, Written P c (x i)) (domain : Domain P c r p x) :
    Written P c (interpret P c r p x domain) := by
  let ρ := Finite.equivFin (Operand r)
  let args := fun i : Fin ((shape D).arity r) => (children (ρ.symm i)).val
  let vals := number r (Value P c) x
  have hd : (p, vals) ∈ (data P c).domain r := by
    change Domain P c r p ((number r (Value P c)).symm ((number r (Value P c)) x))
    simpa only [Equiv.symm_apply_apply] using domain
  refine ⟨RuleExpr.app (R := data P c) r p args, ?_⟩
  have h := RuleEvaluates.app (R := data P c) r p args vals
    (fun i => (children (ρ.symm i)).property) hd
  simpa only [data, vals, Equiv.symm_apply_apply] using h

/-- Compiling the four original expression constructors produces precisely
their monomial-coefficient normal form. -/
def polynomial {f : Fin D.primitiveCount} (p : PolynomialExpression (D.InputCoordinate f) R) :
    Written P c (i := .polynomial f) ⟨p.normalize⟩ := by
  induction p with
  | scalar a =>
    exact application P c (.scalar f) ⟨a⟩
      (fun i => (show Empty from i).elim) (fun i => (show Empty from i).elim) True.intro
  | «variable» i =>
    exact application P c (.variable f) ⟨i⟩
      (fun j => (show Empty from j).elim) (fun j => (show Empty from j).elim) True.intro
  | add a b ha hb =>
    exact application P c (.plus f) PUnit.unit
      (fun j => if (show Bool from j) then ⟨b.normalize⟩ else ⟨a.normalize⟩)
      (fun j => by cases j <;> assumption) True.intro
  | mul a b ha hb =>
    exact application P c (.times f) PUnit.unit
      (fun j => if (show Bool from j) then ⟨b.normalize⟩ else ⟨a.normalize⟩)
      (fun j => by cases j <;> assumption) True.intro

/-- The matrix rule takes all entries simultaneously, including matrices of rank zero. -/
def matrices (m : Entries D R) : Written P c (i := .matrices) ⟨m⟩ :=
  application P c .entries ⟨m⟩
    (fun i => (show Empty from i).elim) (fun i => (show Empty from i).elim) True.intro

/-- The actual operands read from the normal-form candidate, in their input sorts. -/
def candidateInputs (A : SyntaxObject P c) :
    ∀ i, Value P c (inputKind (.assemble : Symbol D) i)
  | none => ⟨⟨A.data.edge, A.data.frame, A.data.frameInverse, A.data.parameter⟩⟩
  | some i => ⟨A.data.primitive i.1 i.2⟩

/-- Each normal-form input has a genuine expression, using finite sums and products. -/
def writeInputs (A : SyntaxObject P c) : ∀ i, Written P c (candidateInputs P c A i)
  | none => matrices P c _
  | some i => by
    simpa only [PolynomialExpression.normalize_encode] using
      polynomial P c (f := i.1) (PolynomialExpression.encode (A.data.primitive i.1 i.2))

/-- Any admissible normal array yields a closed record expression with exactly
its independent semantic interpretation. -/
def writeRecord (A : SyntaxObject P c) : Written P c
    (i := .record) (((evaluation P c).obj A).toComparisonAmbient) :=
  application P c .assemble ⟨A.inverse⟩ (candidateInputs P c A) (writeInputs P c A) A.admissible

/-- Convert a derivation into a defined closed candidate without adding a semantic witness. -/
def candidateOfWritten {i : Kind D} {x : Value P c i} (e : Written P c x) :
    RuleCandidate (data P c) i := ⟨e.val, ⟨x, e.property⟩⟩

/-- Functionality of the primitive rule evaluator fixes the candidate's value. -/
theorem eval_candidateOfWritten {i : Kind D} {x : Value P c i} (e : Written P c x) :
    (candidateOfWritten P c e).eval = x :=
  (RuleCandidate.eval_eq_iff _ _).mpr e.property

/-- Every independent admissible output record is *equal* to an evaluation
of an actual closed rule expression. -/
theorem exists_ruleCandidate (A : SemanticObject P c) :
    ∃ e : RuleCandidate (data P c) (shape D).outputType, e.eval = A.toComparisonAmbient := by
  let a := extractObject P c A
  refine ⟨candidateOfWritten P c (writeRecord P c a),
    (eval_candidateOfWritten P c _).trans (Subtype.ext ?_)⟩
  exact evaluate_coefficients A.val

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
