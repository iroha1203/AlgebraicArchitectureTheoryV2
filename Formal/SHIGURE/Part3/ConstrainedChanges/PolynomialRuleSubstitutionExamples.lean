import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialExpressionRules

/-! # Arity-changing polynomial substitution and a rejected primitive meaning

Definition 8.5's genuine substitutions are tested on a separate rule shape:
an original unary square is replaced by a binary multiplication tree using
the same original input twice. Replacing it by addition instead fails the
actual primitive soundness predicate over the integers. Both tests use the
existing RuleEvaluates semantics, rather than a second evaluator.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialRuleSubstitutionExamples

open MvPolynomial PolynomialExpressionRules

/-- This source vocabulary has a unary square, unlike the binary target
arithmetic grammar. Its input leaves retain the original input names. -/
inductive SquareRule
  | input | square

/-- The source square's sole argument is retained as a Fin 1 position. -/
def squareShape : RuleShape.{0} where
  TypeName := PUnit
  outputType := PUnit.unit
  Rule := SquareRule
  arity
    | SquareRule.input => 0
    | SquareRule.square => 1
  inputType _ _ := PUnit.unit
  resultType _ := PUnit.unit

/-- The source rule semantics reads the original input polynomial and
squares it in full, before any prescribed degree condition is imposed. -/
def squareRules (R I : Type u) [CommRing R] : RuleData squareShape where
  Data _ := MvPolynomial I R
  Parameter
    | SquareRule.input => I
    | SquareRule.square => PUnit
  domain _ := Set.univ
  interpret
    | SquareRule.input, x => X x.val.1
    | SquareRule.square, x => x.val.2 (0 : Fin 1) * x.val.2 (0 : Fin 1)

/-- The source unary rule is translated into a genuine binary target tree
whose two leaves refer to the same original typed placeholder. -/
def squareSubstitution (R I : Type u) [CommRing R] :
    RuleExpressionSubstitution (squareRules R I) (arithmeticRules R I) where
  onType _ := PUnit.unit
  rule
    | SquareRule.input, p =>
        OpenRuleExpr.app (R := arithmeticRules R I) ArithmeticRule.indeterminate p
          (fun j => Fin.elim0 j)
    | SquareRule.square, _ =>
        OpenRuleExpr.app (R := arithmeticRules R I) ArithmeticRule.multiply PUnit.unit
          (fun _ : Fin 2 => OpenRuleExpr.var (0 : Fin 1))

/-- The replacement tree evaluates by the original multiplication rule,
so the genuine arity-changing substitution is sound over every ring. -/
theorem squareSubstitution_sound (R I : Type u) [CommRing R] :
    RuleExpressionSubstitutionSound (squareSubstitution R I) (fun _ p => p) := by
  intro r p values defined
  cases r with
  | input =>
      exact OpenRuleEvaluates.app (R := arithmeticRules R I) ArithmeticRule.indeterminate p
        (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
        (fun j => Fin.elim0 j) (Set.mem_univ _)
  | square =>
      exact OpenRuleEvaluates.app (S := arithmeticShape) (R := arithmeticRules R I)
        (Γ := fun _ : Fin 1 => PUnit.unit)
        (inputs := fun j : Fin 1 => (show MvPolynomial I R from values j))
        ArithmeticRule.multiply PUnit.unit
        (fun _ : Fin 2 =>
          (show OpenRuleExpr (arithmeticRules R I) (fun _ : Fin 1 => PUnit.unit) PUnit.unit from
            OpenRuleExpr.var (0 : Fin 1)))
        (fun _ : Fin 2 => (show MvPolynomial I R from values (0 : Fin 1)))
        (fun _ : Fin 2 => OpenRuleEvaluates.var (S := arithmeticShape)
          (R := arithmeticRules R I) (Γ := fun _ : Fin 1 => PUnit.unit)
          (inputs := fun j : Fin 1 => (show MvPolynomial I R from values j)) (0 : Fin 1))
        (Set.mem_univ _)

/-- Whole syntax readout displays the two actual copies of the translated
original input tree, rather than identifying the source and target shapes. -/
theorem squareSubstitution_expression (R I : Type u) [CommRing R]
    (e : RuleExpr (squareRules R I) PUnit.unit) :
    (squareSubstitution R I).expression
        (RuleExpr.app (R := squareRules R I) SquareRule.square PUnit.unit
          (fun _ : Fin 1 => e)) =
      RuleExpr.app (R := arithmeticRules R I) ArithmeticRule.multiply PUnit.unit
        (fun _ : Fin 2 => (squareSubstitution R I).expression e) := rfl

/-- A deliberately wrong replacement uses addition for the original square.
It has valid typed syntax, so primitive soundness must reject its meaning. -/
def wrongSquareSubstitution (R I : Type u) [CommRing R] :
    RuleExpressionSubstitution (squareRules R I) (arithmeticRules R I) where
  onType _ := PUnit.unit
  rule
    | SquareRule.input, p =>
        OpenRuleExpr.app (R := arithmeticRules R I) ArithmeticRule.indeterminate p
          (fun j => Fin.elim0 j)
    | SquareRule.square, _ =>
        OpenRuleExpr.app (R := arithmeticRules R I) ArithmeticRule.add PUnit.unit
          (fun _ : Fin 2 => OpenRuleExpr.var (0 : Fin 1))

/-- At the original polynomial input one, the arity-changing multiplication tree
satisfies OpenRuleEvaluates with the original square value. -/
theorem squareSubstitution_open_evaluates_one :
    OpenRuleEvaluates (R := arithmeticRules ℤ PUnit) (Γ := fun _ : Fin 1 => PUnit.unit)
      (fun _ : Fin 1 => (C (1 : ℤ) : MvPolynomial PUnit ℤ))
      ((squareSubstitution ℤ PUnit).rule SquareRule.square PUnit.unit)
      ((C (1 : ℤ) : MvPolynomial PUnit ℤ) * C (1 : ℤ)) :=
  squareSubstitution_sound ℤ PUnit SquareRule.square PUnit.unit
    (fun _ : Fin 1 => (C (1 : ℤ) : MvPolynomial PUnit ℤ)) (Set.mem_univ _)

/-- The wrong addition tree fails OpenRuleEvaluates at that same original input
and square value; existing RuleEvaluates uniqueness forces two to equal one. -/
theorem wrongSquareSubstitution_not_open_evaluates_one :
    ¬ OpenRuleEvaluates (R := arithmeticRules ℤ PUnit) (Γ := fun _ : Fin 1 => PUnit.unit)
      (fun _ : Fin 1 => (C (1 : ℤ) : MvPolynomial PUnit ℤ))
      ((wrongSquareSubstitution ℤ PUnit).rule SquareRule.square PUnit.unit)
      ((C (1 : ℤ) : MvPolynomial PUnit ℤ) * C (1 : ℤ)) := by
  intro openBad
  have closedBad := openBad.instantiate
    (fun _ : Fin 1 => constant (I := PUnit) (1 : ℤ))
    (fun _ => evaluate_evaluates (constant (I := PUnit) (1 : ℤ)))
  let wrongTree : RuleExpr (arithmeticRules ℤ PUnit) PUnit.unit :=
    RuleExpr.app (R := arithmeticRules ℤ PUnit) ArithmeticRule.add PUnit.unit
      (fun _ : Fin 2 => constant (I := PUnit) (1 : ℤ))
  have equal : evaluate wrongTree = (C (1 : ℤ) : MvPolynomial PUnit ℤ) * C (1 : ℤ) :=
    ruleEvaluates_unique (evaluate_evaluates wrongTree) closedBad
  have scalar := congrArg (fun p : MvPolynomial PUnit ℤ => constantCoeff p) equal
  change constantCoeff ((C (1 : ℤ) : MvPolynomial PUnit ℤ) + C (1 : ℤ)) =
    constantCoeff ((C (1 : ℤ) : MvPolynomial PUnit ℤ) * C (1 : ℤ)) at scalar
  simp only [map_add, map_mul, constantCoeff_C] at scalar
  exact (by decide : ((1 : ℤ) + 1) ≠ 1 * 1) scalar

/-- At the original polynomial input one, addition returns two and square
returns one. Original RuleEvaluates functionality rejects the wrong
substitution's primitive soundness without assuming any equivalence. -/
theorem wrongSquareSubstitution_not_sound :
    ¬ RuleExpressionSubstitutionSound (wrongSquareSubstitution ℤ PUnit) (fun _ p => p) := by
  intro sound
  exact wrongSquareSubstitution_not_open_evaluates_one
    (sound SquareRule.square PUnit.unit
      (fun _ : Fin 1 => (C (1 : ℤ) : MvPolynomial PUnit ℤ)) (Set.mem_univ _))

end SHIGURE.ConstrainedChanges.PolynomialRuleSubstitutionExamples
