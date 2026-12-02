import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTypedCore
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialExpressionRules

/-! # Generating scalar relations from Chapter 8 typed equations and fixed values

## Implementation notes

Every written equation is compared at each output coordinate. Each declaration
marked fixed contributes its own universal-tuple equation against its designated
polynomial. Fixed coefficients are structural constraints, independently of the
user-specified polynomials in the additional equalities and unit conditions.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates

open CategoryTheory MvPolynomial
open SHIGURE.SemanticChanges
open scoped BigOperators

/-- A written intrinsic polynomial equation, with its actual typed terms. -/
structure TypedDiagramEquation (D : DiagramSignature) (k : Type u) where
  variableCount : ℕ
  lawContext : Fin variableCount → Fin D.typedShape.sortCount
  output : Fin D.typedShape.sortCount
  left : D.typedShape.Term k lawContext output
  right : D.typedShape.Term k lawContext output

/-- The finite intrinsic diagram presentation. The Bool retains whether an
original primitive was declared as an ordinary map or a quantity. All fixed
value and extra coordinate conditions occur in the finite additional arrays. -/
structure PolynomialDiagramSchema (D : DiagramSignature) (k : Type u) [CommRing k] where
  quantityKind : Fin D.primitiveCount → Bool
  lawCount : ℕ
  law : Fin lawCount → TypedDiagramEquation D k
  additionalCount : ℕ
  additional : Fin additionalCount → MvPolynomial D.Slot k
  unitCount : ℕ
  unitPolynomial : Fin unitCount → MvPolynomial D.Slot k

namespace PolynomialDiagramSchema

variable {D : DiagramSignature} {k R : Type u} [CommRing k] [CommRing R]
variable (S : PolynomialDiagramSchema D k)

/-- Finite scalar input coordinates of a typed Law. -/
abbrev InputCoordinates {q : ℕ} (Γ : Fin q → Fin D.typedShape.sortCount) :=
  Σ i : Fin q, Fin (D.typedShape.rank (Γ i))

/-- Scalar-coordinate expansion of intrinsic terms. All frame directions are
retained, and all native inputs keep their independent coordinate blocks. -/
def coordinateTerm {q : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount} :
    ∀ {s}, D.typedShape.Term k Γ s → Fin (D.typedShape.rank s) →
      D.CoordinateTerm k (Fintype.card (InputCoordinates (D := D) Γ))
  | _, .variable i, j => .variable (Fintype.equivFin (InputCoordinates (D := D) Γ) ⟨i, j⟩)
  | _, .primitive f args, j => .primitive f
      (fun i => coordinateTerm (args i.1) ((D.typedInputEquiv f) i).2)
      (Fin.cast (D.typedRank_original (D.output f)) j)
  | _, .arrow e t, j =>
      match h : D.typedArrowEquiv.symm e with
      | .inl a => .edge a
          (fun z => coordinateTerm t (Fin.cast (by
            change _ = D.typedShape.rank (D.typedSource (D.typedArrowEquiv.symm e))
            rw [h]
            exact (D.typedRank_original (D.source a)).symm) z))
          (Fin.cast (by
            change D.typedShape.rank (D.typedTarget (D.typedArrowEquiv.symm e)) = _
            rw [h]
            exact D.typedRank_original (D.target a)) j)
      | .inr (.inl a) => .frame a
          (fun z => coordinateTerm t (Fin.cast (by
            change _ = D.typedShape.rank (D.typedSource (D.typedArrowEquiv.symm e))
            rw [h]
            exact (D.typedRank_original (D.fixedCarrier a)).symm) z))
          (Fin.cast (by
            change D.typedShape.rank (D.typedTarget (D.typedArrowEquiv.symm e)) = _
            rw [h]
            exact D.typedRank_external (a)) j)
      | .inr (.inr a) => .frameInverse a
          (fun z => coordinateTerm t (Fin.cast (by
            change _ = D.typedShape.rank (D.typedSource (D.typedArrowEquiv.symm e))
            rw [h]
            exact (D.typedRank_external (a)).symm) z))
          (Fin.cast (by
            change D.typedShape.rank (D.typedTarget (D.typedArrowEquiv.symm e)) = _
            rw [h]
            exact D.typedRank_original (D.fixedCarrier a)) j)
  | _, .zero _, _ => .scalar 0
  | _, .add a b, j => .add (coordinateTerm a j) (coordinateTerm b j)
  | _, .smul a b, j => .mul (.scalar a) (coordinateTerm b j)

/-- One scalar preservation equation for each output component of each original Law. -/
abbrev ScalarLaw := Σ a : Fin S.lawCount, Fin (D.typedShape.rank (S.law a).output)

/-- Literal finite scalar presentation of the intrinsic Laws and independent
additional equation/unit data. Frame inverse equations are imposed by the
existing candidate-record predicate, rather than duplicated as coefficient data. -/
def presentation : Presentation D k where
  equationCount := Fintype.card S.ScalarLaw
  variableCount a :=
    let l := (Fintype.equivFin S.ScalarLaw).symm a
    Fintype.card (InputCoordinates (D := D) (S.law l.1).lawContext)
  left a :=
    let l := (Fintype.equivFin S.ScalarLaw).symm a
    coordinateTerm (D := D) (S.law l.1).left l.2
  right a :=
    let l := (Fintype.equivFin S.ScalarLaw).symm a
    coordinateTerm (D := D) (S.law l.1).right l.2
  additionalCount := S.additionalCount
  additional := S.additional
  unitCount := S.unitCount
  unitPolynomial := S.unitPolynomial

/-- Equal arrow declarations induce the same action after transporting the two coordinates. -/
private theorem typedArrow_apply_congr (A : SemanticData D R)
    {T : Type u} [CommRing T] [Algebra R T] {e a : D.TypedArrow} (h : e = a)
    (x : Fin (D.typedShape.rank (D.typedSource e)) → T)
    (j : Fin (D.typedShape.rank (D.typedTarget e))) :
    (A.typedArrow e).run x j =
      (A.typedArrow a).run
        (fun i => x (Fin.cast (congrArg (fun f => D.typedShape.rank (D.typedSource f)) h).symm i))
        (Fin.cast (congrArg (fun f => D.typedShape.rank (D.typedTarget f)) h) j) := by
  subst a
  rfl

/-- Reading any scalarized term on an arbitrary test algebra gives the same
component as independent typed interpretation. -/
theorem coordinateTerm_eval {q : ℕ} {Γ : Fin q → Fin D.typedShape.sortCount}
    (A : SemanticData D R) (c : k →+* R) {T : Type u} [CommRing T] [Algebra R T]
    (x : Fin (Fintype.card (InputCoordinates (D := D) Γ)) → T) {s}
    (t : D.typedShape.Term k Γ s) (j : Fin (D.typedShape.rank s)) :
    A.eval c x (coordinateTerm t j) = A.evalTyped c
      (fun i z => x (Fintype.equivFin (InputCoordinates (D := D) Γ) ⟨i, z⟩)) t j := by
  induction t with
  | «variable» => rfl
  | primitive f args ih =>
    simp only [coordinateTerm, SemanticData.eval, SemanticData.evalTyped, ih]
  | arrow e t ih =>
    simp only [coordinateTerm, SemanticData.evalTyped]
    split <;> rename_i a h
    all_goals
      simp only [SemanticData.eval, ih]
      rw [typedArrow_apply_congr A h]
      simp only [SemanticData.typedArrow, retypeLinear_apply, Fin.cast_cast]
  | zero s => simp [coordinateTerm, SemanticData.eval, SemanticData.evalTyped]
  | add a b ha hb => simp [coordinateTerm, SemanticData.eval, SemanticData.evalTyped, ha, hb]
  | smul a b hb => simp [coordinateTerm, SemanticData.eval, SemanticData.evalTyped, hb]

/-- Complete designated values of the fixed declarations of Definition 8.5.
Indexing by the fixed flag itself retains each declaration exactly once. -/
abbrev FixedValues (D : DiagramSignature) (k : Type u) [CommRing k] :=
  (f : {f : Fin D.primitiveCount // D.fixedPrimitive f}) →
    Fin (D.rank (D.output f.val)) → MvPolynomial (D.InputCoordinate f.val) k

/-- One scalar equation with its number of independent input coordinates. -/
structure ScalarEquation (D : DiagramSignature) (k : Type u) where
  arity : ℕ
  lhs : D.CoordinateTerm k arity
  rhs : D.CoordinateTerm k arity

/-- A coefficient expression over a fixed ring uses only scalar constants
and the explicitly numbered variables, even over the zero ring. -/
def scalarExpression {I : Type} {n : ℕ} (number : I → Fin n) :
    PolynomialExpression I k → D.CoordinateTerm k n
  | .scalar a => .scalar a
  | .variable i => .variable (number i)
  | .add a b => .add (scalarExpression number a) (scalarExpression number b)
  | .mul a b => .mul (scalarExpression number a) (scalarExpression number b)

/-- Scalar-expression evaluation agrees with evaluation of its normalized polynomial. -/
theorem scalarExpression_eval {I : Type} {n : ℕ} (number : I → Fin n)
    (p : PolynomialExpression I k) (A : SemanticData D R) (c : k →+* R)
    {T : Type u} [CommRing T] [Algebra R T] (x : Fin n → T) :
    A.eval c x (scalarExpression number p) =
      MvPolynomial.aeval (fun i => x (number i)) (MvPolynomial.map c p.normalize) := by
  induction p with
  | scalar a => simp [scalarExpression, SemanticData.eval, PolynomialExpression.normalize]
  | «variable» i => simp [scalarExpression, SemanticData.eval, PolynomialExpression.normalize]
  | add a b ha hb =>
    simp only [scalarExpression, SemanticData.eval, PolynomialExpression.normalize, map_add, ha, hb]
  | mul a b ha hb =>
    simp only [scalarExpression, SemanticData.eval, PolynomialExpression.normalize, map_mul, ha, hb]

/-- A typed Law at an output coordinate, or a fixed declaration at an output coordinate. -/
abbrev EquationIndex := S.ScalarLaw ⊕
  (Σ f : {f : Fin D.primitiveCount // D.fixedPrimitive f}, Fin (D.rank (D.output f.val)))

/-- Write the left and right sides prescribed by the original declaration. -/
def equationAt (v : FixedValues D k) : S.EquationIndex → ScalarEquation D k
  | .inl ⟨l, j⟩ => ⟨_, coordinateTerm (S.law l).left j, coordinateTerm (S.law l).right j⟩
  | .inr ⟨f, j⟩ =>
      let number := Fintype.equivFin (D.InputCoordinate f.val)
      ⟨_, .primitive f.val (fun i => .variable (number i)) j,
        scalarExpression number (PolynomialExpression.encode (v f j))⟩

/-- The actual coordinate presentation of all typed Laws, translated preservation,
parallel path relations, fixed diagrams, and *all* designated primitive values. -/
def generatedPresentation (v : FixedValues D k) : Presentation D k where
  equationCount := Nat.card S.EquationIndex
  variableCount n := (S.equationAt v ((Finite.equivFin S.EquationIndex).symm n)).arity
  left n := (S.equationAt v ((Finite.equivFin S.EquationIndex).symm n)).lhs
  right n := (S.equationAt v ((Finite.equivFin S.EquationIndex).symm n)).rhs
  additionalCount := S.additionalCount
  additional := S.additional
  unitCount := S.unitCount
  unitPolynomial := S.unitPolynomial

/-- The independent meaning of the written typed Laws in all algebras. -/
def LawsHold (c : k →+* R) (A : SemanticData D R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (l : Fin S.lawCount)
    (x : ∀ i, Fin (D.typedShape.rank ((S.law l).lawContext i)) → T),
    A.evalTyped c x (S.law l).left = A.evalTyped c x (S.law l).right

/-- The written scalar relations hold precisely when the original typed Laws hold
and the extracted polynomials are the specified base-changed values. -/
theorem generated_equations_iff (v : FixedValues D k) (c : k →+* R) (A : SemanticData D R) :
    (∀ (T : Type u) [CommRing T] [Algebra R T] n
      (x : Fin ((S.generatedPresentation v).variableCount n) → T),
      A.eval c x ((S.generatedPresentation v).left n) =
        A.eval c x ((S.generatedPresentation v).right n)) ↔
    S.LawsHold c A ∧ ∀ f j, A.coefficients.primitive f.val j = MvPolynomial.map c (v f j) := by
  let ρ := Finite.equivFin S.EquationIndex
  have strip (T : Type u) [CommRing T] [Algebra R T] :
      (∀ n (x : Fin ((S.generatedPresentation v).variableCount n) → T),
        A.eval c x ((S.generatedPresentation v).left n) =
          A.eval c x ((S.generatedPresentation v).right n)) ↔
      ∀ i : S.EquationIndex, ∀ x : Fin (S.equationAt v i).arity → T,
        A.eval c x (S.equationAt v i).lhs = A.eval c x (S.equationAt v i).rhs := by
    change (∀ n, _) ↔ _
    constructor
    · intro h i
      have e := h (ρ i)
      change ∀ x : Fin (S.equationAt v (ρ.symm (ρ i))).arity → T,
        A.eval c x (S.equationAt v (ρ.symm (ρ i))).lhs =
          A.eval c x (S.equationAt v (ρ.symm (ρ i))).rhs at e
      rwa [ρ.symm_apply_apply i] at e
    · intro h n
      exact h (ρ.symm n)
  constructor
  · intro h
    constructor
    · intro T _ _ l x
      let η := Fintype.equivFin (InputCoordinates (D := D) (S.law l).lawContext)
      funext j
      have e := (strip T).mp (h T) (.inl ⟨l, j⟩) (fun z => x (η.symm z).1 (η.symm z).2)
      let y (i : Fin (S.law l).variableCount)
          (z : Fin (D.typedShape.rank ((S.law l).lawContext i))) : T :=
        x (η.symm (η ⟨i, z⟩)).1 (η.symm (η ⟨i, z⟩)).2
      have hy : y = x := by
        funext i z
        exact congrArg (fun p : InputCoordinates (D := D) (S.law l).lawContext => x p.1 p.2)
          (η.symm_apply_apply ⟨i, z⟩)
      simp only [equationAt, coordinateTerm_eval] at e
      change A.evalTyped c y (S.law l).left j = A.evalTyped c y (S.law l).right j at e
      rwa [hy] at e
    · intro f j
      let η := Fintype.equivFin (D.InputCoordinate f.val)
      have e := (strip (MvPolynomial (D.InputCoordinate f.val) R)).mp
        (h _) (.inr ⟨f, j⟩) (fun z => MvPolynomial.X (η.symm z))
      simpa only [equationAt, SemanticData.eval, scalarExpression_eval,
        PolynomialExpression.normalize_encode, η, Equiv.symm_apply_apply,
        MvPolynomial.aeval_X_left_apply, SemanticData.coefficients,
        NaturalScalarOperation.coefficients] using e
  · rintro ⟨laws, fixed⟩ T _ _
    apply (strip T).mpr
    intro i x
    rcases i with ⟨l, j⟩ | ⟨f, j⟩
    · simpa only [equationAt, coordinateTerm_eval] using
        congrFun (laws T l (fun a b => x (Fintype.equivFin
          (InputCoordinates (D := D) (S.law l).lawContext) ⟨a, b⟩))) j
    · simp only [equationAt, SemanticData.eval, scalarExpression_eval, PolynomialExpression.normalize_encode]
      rw [← fixed f j]
      exact (A.primitive f.val).run_eq_aeval _ j

end PolynomialDiagramSchema
end SHIGURE.ConstrainedChanges.PolynomialCandidates
