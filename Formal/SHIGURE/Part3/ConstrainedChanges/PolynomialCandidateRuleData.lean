import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAdmissibility
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules

/-! # The polynomial syntax as a typed system of admissible rules

## Implementation notes

Polynomial expressions use the four constructors of the written language.
Matrix entries and retained parameters are independent ring parameters. The
last rule takes every primitive output and the matrices as inputs and checks
the coefficient and inverse equations before producing an independent record.
The ordinary rule evaluator then supplies the value of any closed expression.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules

open CategoryTheory MvPolynomial
open PolynomialDiagramSchema

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- Index of a scalar polynomial output in the finite diagram. -/
abbrev Component (D : DiagramSignature) := Σ f : Fin D.primitiveCount, Fin (D.rank (D.output f))

/-- The sorts of the rules in Definition 8.5. -/
inductive Kind (D : DiagramSignature)
  | polynomial (f : Fin D.primitiveCount)
  | matrices
  | record

/-- All matrices and actual retained parameters have independent entries. -/
structure Entries (D : DiagramSignature) (R : Type u) where
  edge : ∀ e, Matrix (Fin (D.rank (D.target e))) (Fin (D.rank (D.source e))) R
  frame : ∀ a, Matrix (Fin (D.rank (D.fixedCarrier a))) (Fin (D.rank (D.fixedCarrier a))) R
  backward : ∀ a, Matrix (Fin (D.rank (D.fixedCarrier a))) (Fin (D.rank (D.fixedCarrier a))) R
  parameter : Fin D.parameterCount → R

/-- The primitive scalar, variable, addition, multiplication, matrix and assembly rules. -/
inductive Symbol (D : DiagramSignature)
  | scalar (f : Fin D.primitiveCount)
  | variable (f : Fin D.primitiveCount)
  | plus (f : Fin D.primitiveCount)
  | times (f : Fin D.primitiveCount)
  | entries
  | assemble

/-- Operands of a polynomial rule, prior to finite numbering. -/
def Operand : Symbol D → Type
  | .scalar _ | .variable _ | .entries => Empty
  | .plus _ | .times _ => Bool
  | .assemble => Option (Component D)

/-- Every rule has finitely many input operands, including the assembly rule. -/
instance operandFinite (r : Symbol D) : Finite (Operand r) := by
  cases r <;> dsimp [Operand] <;> infer_instance

/-- Sort at an input occurrence of the rule. -/
def inputKind : (r : Symbol D) → Operand r → Kind D
  | .scalar _, i | .variable _, i | .entries, i => nomatch i
  | .plus f, _ | .times f, _ => .polynomial f
  | .assemble, none => .matrices
  | .assemble, some i => .polynomial i.1

/-- Output sort of each generator. -/
def outputKind : Symbol D → Kind D
  | .scalar f | .variable f | .plus f | .times f => .polynomial f
  | .entries => .matrices
  | .assemble => .record

/-- The actual finite-arity shape required by Definition 8.1. -/
def shape (D : DiagramSignature) : RuleShape where
  TypeName := Kind D
  outputType := .record
  Rule := Symbol D
  arity r := Nat.card (Operand r)
  inputType r i := inputKind r ((Finite.equivFin (Operand r)).symm i)
  resultType := outputKind

/-- Semantic values of the intermediate types. All proof conditions on records
are derived from the degree, inverse, and ambient coefficient equations at assembly. -/
def Value (P : Presentation D k) (c : k →+* R) : Kind D → Type (u+1)
  | .polynomial f => ULift.{u+1} (MvPolynomial (D.InputCoordinate f) R)
  | .matrices => ULift.{u+1} (Entries D R)
  | .record => SemanticObject P.comparisonAmbient c

/-- Ring coefficients, variable labels, matrix entries and inverse variables. -/
def Param (P : Presentation D k) (R : Type u) : Symbol D → Type (u+1)
  | .scalar _ => ULift.{u+1} R
  | .variable f => ULift.{u+1} (D.InputCoordinate f)
  | .plus _ | .times _ => PUnit.{u+2}
  | .entries => ULift.{u+1} (Entries D R)
  | .assemble => ULift.{u+1} (Fin P.unitCount → R)

/-- Numbering an input tuple is precisely reindexing a dependent product. -/
def number (r : Symbol D) (V : Kind D → Type*)
    : (∀ i, V (inputKind r i)) ≃ ((i : Fin ((shape D).arity r)) → V ((shape D).inputType r i)) :=
  Equiv.piCongrLeft' (fun i => V (inputKind r i)) (Finite.equivFin (Operand r))

/-- Assemble the computed polynomial arrays with the specified matrix and parameter entries. -/
def assemble (P : Presentation D k) (c : k →+* R) (args : ∀ i, Value P c (inputKind (.assemble : Symbol D) i)) :
    SyntaxData D R where
  primitive f j := (args (some ⟨f, j⟩)).down
  edge := (args none).down.edge
  frame := (args none).down.frame
  frameInverse := (args none).down.backward
  parameter := (args none).down.parameter

/-- The output rule tests the polynomial coefficient residuals and explicit unit equations. -/
def Domain (P : Presentation D k) (c : k →+* R) :
    (r : Symbol D) → Param P R r → (∀ i, Value P c (inputKind r i)) → Prop
  | .assemble, p, x => SyntaxAdmissible P c (assemble P c x) p.down
  | .scalar _, _, _ | .variable _, _, _ | .plus _, _, _ | .times _, _, _ | .entries, _, _ => True

/-- Each operation interprets its actual input values. The assembly result
contains natural operations on every coefficient algebra. -/
def interpret (P : Presentation D k) (c : k →+* R) :
    (r : Symbol D) → (p : Param P R r) → (x : ∀ i, Value P c (inputKind r i)) →
      Domain P c r p x → Value P c (outputKind r)
  | .scalar _, p, _, _ => ⟨C p.down⟩
  | .variable _, p, _, _ => ⟨X p.down⟩
  | .plus _, _, x, _ => ⟨(x false).down + (x true).down⟩
  | .times _, _, x, _ => ⟨(x false).down * (x true).down⟩
  | .entries, p, _, _ => p
  | .assemble, p, x, h =>
    SemanticObject.toComparisonAmbient (⟨(assemble P c x).evaluate,
      evaluate_admissible P c ⟨assemble P c x, p.down, h⟩⟩ : SemanticObject P c)

/-- Definition 8.1 specialized to the polynomial evaluation and assembly rules. -/
def data (P : Presentation D k) (c : k →+* R) : RuleData (shape D) where
  Data := Value P c
  Parameter := Param P R
  domain r := {z | Domain P c r z.1 ((number r (Value P c)).symm z.2)}
  interpret r z := interpret P c r z.val.1 ((number r (Value P c)).symm z.val.2) z.property

/-- Ambient comparisons retain the entire independent natural linear comparison. -/
instance outputGroupoid (P : Presentation D k) (c : k →+* R) :
    Groupoid ((data P c).Data (shape D).outputType) :=
  semanticGroupoid P.comparisonAmbient c

/-- Written independent admissibility predicate on output records. -/
def predicates (P : Presentation D k) (c : k →+* R) : AdmissibleData (data P c)
  | .record => {A | SemanticAdmissible P c A.val}
  | .polynomial _ | .matrices => Set.univ

/-- The scalar and matrix rules are total. The final rule is locally sound by
the coefficient, inverse-frame and unit equations in its domain. -/
theorem locallySound (P : Presentation D k) (c : k →+* R) :
    LocallySound (data P c) (predicates P c) := by
  intro r p x hd _
  cases r with
  | scalar | «variable» | plus | times | entries => trivial
  | assemble =>
    exact evaluate_admissible P c
      ⟨assemble P c ((number .assemble (Value P c)).symm x), p.down, hd⟩

/-- The actual comparison-invariance field of Definition 8.1 for generated presentations. -/
theorem comparisonInvariant (S : PolynomialDiagramSchema D k) (v : FixedValues D k) (c : k →+* R)
    (extra : AdditionalComparisonInvariant (S.generatedPresentation v) c) :
    ComparisonInvariant (data (S.generatedPresentation v) c) (predicates (S.generatedPresentation v) c) := by
  intro A B g
  exact ⟨S.admissible_of_comparison v c extra (A := A.raw) (B := B.raw) g,
    S.admissible_of_comparison v c extra (A := B.raw) (B := A.raw) (Groupoid.inv g)⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.PolynomialRules
