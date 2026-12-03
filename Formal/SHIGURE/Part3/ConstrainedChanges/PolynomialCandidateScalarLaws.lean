import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAdmissibility

/-! # Finite scalar Laws on the original typed quantities of Definition 8.5

A scalar observation reads a component of a term with fixed value sort, or a
retained scalar parameter. A primitive is applied to its declared typed input
terms before its value is read. Fixed scalar outputs can be multiplied even when
the signature contains no multiplication operation.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory MvPolynomial
open SHIGURE.SemanticChanges
open PolynomialDiagramSchema

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]

/-- The only coordinates readable as scalars are fixed under comparison.
A moving vector can still be observed through any declared quantity or frame. -/
inductive ScalarProbe (D : DiagramSignature) (k : Type u) {q : ℕ}
    (Γ : Fin q → Fin D.typedShape.sortCount) where
  | coordinate (s : Fin D.typedShape.sortCount) (fixed : D.typedShape.fixedSort s)
      (term : D.typedShape.Term k Γ s) (j : Fin (D.typedShape.rank s))
  | parameter (p : Fin D.parameterCount)

namespace ScalarProbe

variable {q : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount}

/-- Apply the actual primitive to its original argument occurrences and read
the designated component of its fixed value sort. -/
def primitive (f : Fin D.primitiveCount) (fixed : D.fixedSort (D.output f))
    (args : ∀ i, D.typedShape.Term k Γ (D.originalSort (D.input f i)))
    (j : Fin (D.rank (D.output f))) : ScalarProbe D k Γ :=
  .coordinate (D.originalSort (D.output f))
    (by simpa only [DiagramSignature.typedShape, DiagramSignature.originalSort,
      Equiv.symm_apply_apply] using fixed)
    (@PolynomialChangeShape.Term.primitive D.typedShape k q Γ f args)
    (Fin.cast (D.typedRank_original (D.output f)).symm j)

/-- Direct interpretation in the original natural maps, before coefficient expansion. -/
def eval (p : ScalarProbe D k Γ) (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.typedShape.rank (Γ i)) → T) : T :=
  match p with
  | .coordinate _ _ t j => A.evalTyped c x t j
  | .parameter i => algebraMap R T (A.parameter i)

/-- Compile a typed scalar readout to the finite coordinates of all input slots. -/
def lower : ScalarProbe D k Γ → D.CoordinateTerm k (Fintype.card (InputCoordinates (D := D) Γ))
  | .coordinate _ _ t j => coordinateTerm t j
  | .parameter i => .parameter i

/-- The lowered readout has its original scalar value on every test algebra. -/
theorem lower_eval (p : ScalarProbe D k Γ) (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : Fin (Fintype.card (InputCoordinates (D := D) Γ)) → T) :
    A.eval c x p.lower = p.eval c A
      (fun i j => x (Fintype.equivFin (InputCoordinates (D := D) Γ) ⟨i, j⟩)) := by
  cases p with
  | coordinate s hs t j => exact coordinateTerm_eval A c x t j
  | parameter i => rfl

/-- A comparison carries the typed inputs and fixes the observed scalar. -/
theorem eval_comm (p : ScalarProbe D k Γ) {P : Presentation D k} {c : k →+* R}
    {A B : SemanticObject P c} (g : A ⟶ B) {T : Type u} [CommRing T] [Algebra R T]
    (x : ∀ i, Fin (D.typedShape.rank (Γ i)) → T) :
    p.eval c A.val x = p.eval c B.val (fun i => g.typedLinear (Γ i) (x i)) := by
  cases p with
  | coordinate s fixed t j =>
    have h := g.evalTyped_comm x t
    rw [g.typedLinear_fixed s fixed] at h
    exact congrFun h j
  | parameter i => exact congrArg (algebraMap R T) (congrFun g.parameter i)

end ScalarProbe

/-- The scalar language is the finite polynomial expression language, with
original typed observations at its leaves and coefficients in the base ring. -/
abbrev ScalarFormula (D : DiagramSignature) (k : Type u) {q : ℕ}
    (Γ : Fin q → Fin D.typedShape.sortCount) := PolynomialExpression (ScalarProbe D k Γ) k

namespace ScalarFormula

variable {q : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount}

/-- Evaluate the original scalar Law by ring operations on the actual observations. -/
def eval (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.typedShape.rank (Γ i)) → T) :
    ScalarFormula D k Γ → T
  | .scalar a => algebraMap R T (c a)
  | .variable p => p.eval c A x
  | .add a b => eval c A x a + eval c A x b
  | .mul a b => eval c A x a * eval c A x b

/-- Lower scalar coefficients, sums and products without adding primitive symbols. -/
def lower : ScalarFormula D k Γ → D.CoordinateTerm k (Fintype.card (InputCoordinates (D := D) Γ))
  | .scalar a => .scalar a
  | .variable p => p.lower
  | .add a b => .add (lower a) (lower b)
  | .mul a b => .mul (lower a) (lower b)

/-- Translation preserves each formula on all coefficient algebras and tuples. -/
theorem lower_eval (e : ScalarFormula D k Γ) (c : k →+* R) (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T]
    (x : Fin (Fintype.card (InputCoordinates (D := D) Γ)) → T) :
    A.eval c x (lower e) = eval c A
      (fun i j => x (Fintype.equivFin (InputCoordinates (D := D) Γ) ⟨i, j⟩)) e := by
  induction e with
  | scalar a => rfl
  | «variable» p => exact p.lower_eval c A x
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb

/-- Products of scalar readouts are preserved even if their inputs transform nontrivially. -/
theorem eval_comm (e : ScalarFormula D k Γ) {P : Presentation D k} {c : k →+* R}
    {A B : SemanticObject P c} (g : A ⟶ B) {T : Type u} [CommRing T] [Algebra R T]
    (x : ∀ i, Fin (D.typedShape.rank (Γ i)) → T) :
    eval c A.val x e = eval c B.val (fun i => g.typedLinear (Γ i) (x i)) e := by
  induction e with
  | scalar a => rfl
  | «variable» p => exact p.eval_comm g x
  | add a b ha hb => exact congrArg₂ (· + ·) ha hb
  | mul a b ha hb => exact congrArg₂ (· * ·) ha hb

end ScalarFormula

/-- A finite scalar Law in its declared vector context. -/
structure ScalarLaw (D : DiagramSignature) (k : Type u) where
  variableCount : ℕ
  lawContext : Fin variableCount → Fin D.typedShape.sortCount
  left : ScalarFormula D k lawContext
  right : ScalarFormula D k lawContext

namespace ScalarLaw

variable (l : ScalarLaw D k)

/-- Direct satisfaction of the source Law on every test algebra and every original vector tuple. -/
def Holds (c : k →+* R) (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : ∀ i, Fin (D.typedShape.rank (l.lawContext i)) → T),
    ScalarFormula.eval c A x l.left = ScalarFormula.eval c A x l.right

/-- The scalar equation produced by the compiler, with one independent variable per input coordinate. -/
def equation : ScalarEquation D k :=
  ⟨_, ScalarFormula.lower l.left, ScalarFormula.lower l.right⟩

/-- The generated equation has precisely the source Law's solutions over every algebra. -/
theorem equation_holds_iff (c : k →+* R) (A : SemanticData D R) :
    l.equation.Holds c A ↔ l.Holds c A := by
  let η := Fintype.equivFin (InputCoordinates (D := D) l.lawContext)
  constructor
  · intro h T _ _ x
    let tuple (i : InputCoordinates (D := D) l.lawContext) : T := x i.1 i.2
    have eqn := h T (fun z => tuple (η.symm z))
    change A.eval c _ (ScalarFormula.lower l.left) = A.eval c _ (ScalarFormula.lower l.right) at eqn
    rw [ScalarFormula.lower_eval, ScalarFormula.lower_eval] at eqn
    have lift : (fun i j => tuple (η.symm (η ⟨i, j⟩))) = x := by
      funext i j
      exact congrArg tuple (η.symm_apply_apply ⟨i, j⟩)
    change ScalarFormula.eval c A (fun i j => tuple (η.symm (η ⟨i, j⟩))) l.left =
      ScalarFormula.eval c A (fun i j => tuple (η.symm (η ⟨i, j⟩))) l.right at eqn
    rwa [lift] at eqn
  · intro h T _ _ x
    change A.eval c x (ScalarFormula.lower l.left) = A.eval c x (ScalarFormula.lower l.right)
    rw [ScalarFormula.lower_eval, ScalarFormula.lower_eval]
    exact h T _

/-- All coefficients of the general-input residual vanish exactly when the original Law holds.
In the reverse direction the test algebra is the polynomial ring itself. -/
theorem residuals_iff (c : k →+* R) (A : SyntaxData D R) :
    (∀ ν, coeff ν (A.expand c l.equation.lhs - A.expand c l.equation.rhs) = 0) ↔
      l.Holds c A.evaluate := by
  rw [← l.equation_holds_iff]
  constructor
  · intro h T _ _ x
    rw [← expand_eval c A, ← expand_eval c A]
    apply congrArg (MvPolynomial.aeval x)
    apply sub_eq_zero.mp
    exact MvPolynomial.ext _ _ (fun ν => by simpa only [coeff_zero] using h ν)
  · intro h ν
    have eqn := h (MvPolynomial (Fin l.equation.arity) R) MvPolynomial.X
    rw [← expand_eval c A, ← expand_eval c A, MvPolynomial.aeval_X_left_apply,
      MvPolynomial.aeval_X_left_apply] at eqn
    simp only [eqn, sub_self, coeff_zero]

/-- Pull arbitrary target inputs back along the inverse comparison. -/
theorem holds_of_comparison {P : Presentation D k} {c : k →+* R}
    {A B : SemanticObject P c} (g : A ⟶ B) (h : l.Holds c A.val) : l.Holds c B.val := by
  intro T _ _ x
  let inv : B ⟶ A := Groupoid.inv g
  rw [ScalarFormula.eval_comm l.left inv x, ScalarFormula.eval_comm l.right inv x]
  exact h T _

end ScalarLaw

namespace Presentation

variable (P : Presentation D k) {I : Type} [Finite I] (L : I → ScalarLaw D k)

/-- Append the original finite family as structural equations in the actual generator domain. -/
def appendScalarLaws : Presentation D k := P.appendEquations (fun i => (L i).equation)

/-- The appended presentation imposes exactly its old conditions and the original scalar Laws. -/
theorem semanticAdmissible_appendScalarLaws_iff (c : k →+* R) (A : SemanticData D R) :
    SemanticAdmissible (P.appendScalarLaws L) c A ↔ SemanticAdmissible P c A ∧ ∀ i, (L i).Holds c A := by
  rw [appendScalarLaws, P.semanticAdmissible_append_iff]
  exact and_congr_right fun _ => forall_congr' fun i => (L i).equation_holds_iff c A

/-- The normal-form record passes the assembly rule precisely when the old record
passes and its natural operations satisfy every original scalar Law. -/
theorem syntaxAdmissible_appendScalarLaws_iff (c : k →+* R) (A : SyntaxData D R)
    (t : Fin P.unitCount → R) :
    SyntaxAdmissible (P.appendScalarLaws L) c A t ↔ SyntaxAdmissible P c A t ∧
      ∀ i, (L i).Holds c A.evaluate := by
  change SyntaxAdmissible (P.appendEquations (fun i => (L i).equation)) c A t ↔ _
  exact (P.syntaxAdmissible_append_iff (fun i => (L i).equation) c A t).trans
    (and_congr_right fun _ => forall_congr' fun i => (L i).residuals_iff c A)

/-- Given comparison preservation of the old predicate, no further comparison
hypothesis is required for the newly appended scalar Laws. -/
theorem admissible_appendScalarLaws_of_comparison {c : k →+* R}
    {A B : SemanticObject (rawPresentation D k) c} (g : A ⟶ B)
    (old : SemanticAdmissible P c A.val → SemanticAdmissible P c B.val)
    (h : SemanticAdmissible (P.appendScalarLaws L) c A.val) :
    SemanticAdmissible (P.appendScalarLaws L) c B.val := by
  obtain ⟨base, laws⟩ := (P.semanticAdmissible_appendScalarLaws_iff L c A.val).mp h
  exact (P.semanticAdmissible_appendScalarLaws_iff L c B.val).mpr
    ⟨old base, fun i => (L i).holds_of_comparison g (laws i)⟩

end Presentation

end SHIGURE.ConstrainedChanges.PolynomialCandidates
