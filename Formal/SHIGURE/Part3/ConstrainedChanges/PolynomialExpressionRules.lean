import Formal.SHIGURE.Part3.ConstrainedChanges.RuleExpressionSubstitution
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedMonomialCoefficients

/-! # Primitive arithmetic rules and full polynomial normal forms

Definition 8.5 generates polynomials from constants, variables, sums and
products. The rules below are an actual RuleData instance. Every polynomial
has an evaluated finite expression in these rules, and its normal form is
the whole original multivariate polynomial. Degree is tested only on that
final polynomial, never by truncating intermediate arithmetic expressions.

## Implementation notes

Polynomial induction constructs expression trees from C/X/add/mul; a whole
polynomial or completed record is not a nullary rule parameter. Quote uses
choice among these proved finite trees. The canonical normal form is the
polynomial (or its bounded coefficient array), so choosing a quote introduces
no extra semantic data. A separate unary-square shape below tests genuine
arity-changing substitution into this grammar.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialExpressionRules

open MvPolynomial PolynomialRealizations

/-- Exactly the primitive arithmetic generators of Definition 8.5. -/
inductive ArithmeticRule
  | constant | indeterminate | add | multiply

/-- The common arithmetic shape uses nullary constants/variables and
binary sums/products. Variable names belong to parameters, not the shape. -/
def arithmeticShape : RuleShape.{0} where
  TypeName := PUnit
  outputType := PUnit.unit
  Rule := ArithmeticRule
  arity
    | ArithmeticRule.constant | ArithmeticRule.indeterminate => 0
    | ArithmeticRule.add | ArithmeticRule.multiply => 2
  inputType _ _ := PUnit.unit
  resultType _ := PUnit.unit

/-- Actual polynomial arithmetic, before imposing any final degree bound
or record residual. Every intermediate polynomial is retained in full. -/
def arithmeticRules (R I : Type u) [CommRing R] : RuleData arithmeticShape where
  Data _ := MvPolynomial I R
  Parameter
    | ArithmeticRule.constant => R
    | ArithmeticRule.indeterminate => I
    | ArithmeticRule.add | ArithmeticRule.multiply => PUnit
  domain _ := Set.univ
  interpret
    | ArithmeticRule.constant, x => C x.val.1
    | ArithmeticRule.indeterminate, x => X x.val.1
    | ArithmeticRule.add, x => x.val.2 (0 : Fin 2) + x.val.2 (1 : Fin 2)
    | ArithmeticRule.multiply, x => x.val.2 (0 : Fin 2) * x.val.2 (1 : Fin 2)

variable {R I : Type u} [CommRing R]

/-- An original scalar coefficient is the sole parameter of a constant leaf. -/
def constant (a : R) : RuleExpr (arithmeticRules R I) PUnit.unit :=
  RuleExpr.app (R := arithmeticRules R I) ArithmeticRule.constant a (fun j => Fin.elim0 j)

/-- An original input coordinate is the sole parameter of a variable leaf. -/
def variableExpr (i : I) : RuleExpr (arithmeticRules R I) PUnit.unit :=
  RuleExpr.app (R := arithmeticRules R I) ArithmeticRule.indeterminate i (fun j => Fin.elim0 j)

/-- Binary sum of two actual arithmetic expression trees. -/
def addition (e f : RuleExpr (arithmeticRules R I) PUnit.unit) :
    RuleExpr (arithmeticRules R I) PUnit.unit :=
  RuleExpr.app (R := arithmeticRules R I) ArithmeticRule.add PUnit.unit
    (Fin.cases (motive := fun _ : Fin 2 => RuleExpr (arithmeticRules R I) PUnit.unit)
      e (fun _ => f))

/-- Binary product of two actual arithmetic expression trees. -/
def multiplication (e f : RuleExpr (arithmeticRules R I) PUnit.unit) :
    RuleExpr (arithmeticRules R I) PUnit.unit :=
  RuleExpr.app (R := arithmeticRules R I) ArithmeticRule.multiply PUnit.unit
    (Fin.cases (motive := fun _ : Fin 2 => RuleExpr (arithmeticRules R I) PUnit.unit)
      e (fun _ => f))

/-- The full polynomial normal form of an original arithmetic tree. -/
def evaluate : {t : arithmeticShape.TypeName} → RuleExpr (arithmeticRules R I) t →
    MvPolynomial I R
  | _, .app ArithmeticRule.constant a _ => C a
  | _, .app ArithmeticRule.indeterminate i _ => X i
  | _, .app ArithmeticRule.add _ args => evaluate (args (0 : Fin 2)) + evaluate (args (1 : Fin 2))
  | _, .app ArithmeticRule.multiply _ args => evaluate (args (0 : Fin 2)) * evaluate (args (1 : Fin 2))

/-- Normalization is evaluation in the original RuleData, with every
application's actual domain retained in RuleEvaluates. -/
theorem evaluate_evaluates {t : arithmeticShape.TypeName}
    (e : RuleExpr (arithmeticRules R I) t) : RuleEvaluates e (evaluate e) := by
  induction e with
  | app r p children ih =>
      cases r with
      | constant =>
          exact RuleEvaluates.app (R := arithmeticRules R I) ArithmeticRule.constant p children (fun j => Fin.elim0 j)
            (fun j => Fin.elim0 j) (Set.mem_univ _)
      | indeterminate =>
          exact RuleEvaluates.app (R := arithmeticRules R I) ArithmeticRule.indeterminate p children (fun j => Fin.elim0 j)
            (fun j => Fin.elim0 j) (Set.mem_univ _)
      | add =>
          exact RuleEvaluates.app (R := arithmeticRules R I) ArithmeticRule.add p children (fun j => evaluate (children j)) ih
            (Set.mem_univ _)
      | multiply =>
          exact RuleEvaluates.app (R := arithmeticRules R I) ArithmeticRule.multiply p children (fun j => evaluate (children j)) ih
            (Set.mem_univ _)

/-- Every full polynomial is generated by actual finite C/X/add/mul trees.
This is object generation, not an assumption that the polynomial is in an image. -/
theorem exists_expression (p : MvPolynomial I R) :
    ∃ e : RuleExpr (arithmeticRules R I) PUnit.unit, evaluate e = p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨constant a, rfl⟩
  | add p q hp hq =>
      obtain ⟨e, he⟩ := hp
      obtain ⟨f, hf⟩ := hq
      exact ⟨addition e f, congrArg₂ (· + ·) he hf⟩
  | mul_X p i hp =>
      obtain ⟨e, he⟩ := hp
      exact ⟨multiplication e (variableExpr i), congrArg (· * X i) he⟩

/-- Quote a polynomial using the proved arithmetic generation theorem;
the parameter grammar itself still contains only individual scalars/names. -/
def quote (p : MvPolynomial I R) : RuleExpr (arithmeticRules R I) PUnit.unit :=
  Classical.choose (exists_expression p)

/-- Quote followed by normalization recovers the whole original polynomial. -/
theorem evaluate_quote (p : MvPolynomial I R) : evaluate (quote p) = p :=
  Classical.choose_spec (exists_expression p)

/-- The quoted tree is a defined candidate in the existing RuleCandidate type. -/
def quoteCandidate (p : MvPolynomial I R) : RuleCandidate (arithmeticRules R I) PUnit.unit :=
  ⟨quote p, ⟨evaluate (quote p), evaluate_evaluates (quote p)⟩⟩

/-- Original candidate evaluation recovers the quoted polynomial as well. -/
theorem quoteCandidate_eval (p : MvPolynomial I R) : (quoteCandidate p).eval = p :=
  ((RuleCandidate.eval_eq_iff _ _).2 (evaluate_evaluates (quote p))).trans (evaluate_quote p)

/-- The prescribed degree condition is checked only on the final full
polynomial normal form of the original expression tree. -/
abbrev BoundedExpression (R I : Type u) [CommRing R] (d : ℕ) :=
  {e : RuleExpr (arithmeticRules R I) PUnit.unit //
    evaluate e ∈ MvPolynomial.restrictTotalDegree I R d}

variable [Finite I]

/-- Extract every bounded monomial coefficient from the final normal form,
using the existing native restricted-polynomial linear equivalence. -/
def boundedCoefficients (d : ℕ) (e : BoundedExpression R I d) : BoundedMonomial I d → R :=
  (boundedPolynomialEquiv R I d).symm ⟨evaluate e.val, e.property⟩

/-- Every bounded coefficient array has an actual arithmetic-tree quote.
Boundedness of the final tree is proved from its whole polynomial value. -/
def quoteBounded (d : ℕ) (c : BoundedMonomial I d → R) : BoundedExpression R I d :=
  ⟨quote (boundedPolynomialEquiv R I d c).val, by
    rw [evaluate_quote]
    exact (boundedPolynomialEquiv R I d c).property⟩

/-- Generation recovers all prescribed coefficient entries exactly. -/
theorem boundedCoefficients_quoteBounded (d : ℕ) (c : BoundedMonomial I d → R) :
    boundedCoefficients d (quoteBounded d c) = c := by
  apply (boundedPolynomialEquiv R I d).injective
  change (boundedPolynomialEquiv R I d)
      ((boundedPolynomialEquiv R I d).symm
        ⟨evaluate (quoteBounded d c).val, (quoteBounded d c).property⟩) =
    boundedPolynomialEquiv R I d c
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  exact evaluate_quote _

/-- Normal-form extraction and regeneration retain the entire original
bounded polynomial, including its coefficients outside the bound being zero. -/
theorem quoteBounded_evaluate (d : ℕ) (e : BoundedExpression R I d) :
    evaluate (quoteBounded d (boundedCoefficients d e)).val = evaluate e.val :=
  (evaluate_quote _).trans (congrArg Subtype.val
    ((boundedPolynomialEquiv R I d).apply_symm_apply ⟨evaluate e.val, e.property⟩))

end SHIGURE.ConstrainedChanges.PolynomialExpressionRules
