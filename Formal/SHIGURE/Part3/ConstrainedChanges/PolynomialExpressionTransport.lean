import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialExpressionRules
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedPrimitiveCoefficientTransport

/-! # Arbitrary coefficient transport of actual arithmetic-rule expressions

The coefficient action of Definition 8.5 is an actual RuleMap on C/X/add/mul
generators. Its original RuleEvaluates action proves whole-polynomial
normalization compatibility. Final bounded coefficient arrays are transported
entry by entry through the existing restricted-polynomial equivalence.

## Implementation notes

Same-shape RuleMap is used here because the arithmetic symbols and arities
really remain the same. Shape-changing substitutions use the separate
RuleExpressionSubstitution API. All ring maps are allowed; scalar restriction
on every target algebra supplies the original native evaluation readout.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialExpressionRules

open MvPolynomial PolynomialRealizations

variable {R S T I : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- The primitive arithmetic coefficient action maps constants, retains
input names, and retains the actual binary sum/product constructors. -/
def coefficientRuleMap (f : R →+* S) :
    RuleMap (arithmeticRules R I) (arithmeticRules S I) where
  onData _ p := MvPolynomial.map f p
  onParameter
    | ArithmeticRule.constant, a => f a
    | ArithmeticRule.indeterminate, i => i
    | ArithmeticRule.add, p => p
    | ArithmeticRule.multiply, p => p
  domain_mem _ _ := Set.mem_univ _
  interpret_comm r x := by
    cases r with
    | constant => exact MvPolynomial.map_C f x.val.1
    | indeterminate => exact MvPolynomial.map_X f x.val.1
    | add =>
        exact map_add (MvPolynomial.map f)
          (show MvPolynomial I R from x.val.2 (0 : Fin 2))
          (show MvPolynomial I R from x.val.2 (1 : Fin 2))
    | multiply =>
        exact map_mul (MvPolynomial.map f)
          (show MvPolynomial I R from x.val.2 (0 : Fin 2))
          (show MvPolynomial I R from x.val.2 (1 : Fin 2))

/-- Original rule evaluation and its proved functionality identify the
transported tree's whole polynomial with entrywise coefficient transport. -/
theorem coefficientRuleMap_evaluate (f : R →+* S)
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t) :
    evaluate ((coefficientRuleMap f).expression e) = MvPolynomial.map f (evaluate e) :=
  ruleEvaluates_unique (evaluate_evaluates _)
    ((coefficientRuleMap f).evaluates (evaluate_evaluates e))

/-- Quote need not choose the same raw tree in two rings: its actual
transported tree has precisely the whole transported polynomial normal form. -/
theorem coefficientRuleMap_quote (f : R →+* S) (p : MvPolynomial I R) :
    evaluate ((coefficientRuleMap f).expression (quote p)) = MvPolynomial.map f p :=
  (coefficientRuleMap_evaluate f (quote p)).trans
    (congrArg (MvPolynomial.map f) (evaluate_quote p))

/-- Identity coefficient change preserves the entire original expression
tree, rather than only its normalized polynomial. -/
theorem coefficientRuleMap_expression_id
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t) :
    (coefficientRuleMap (I := I) (RingHom.id R)).expression e = e := by
  induction e with
  | app r p children ih =>
      change RuleExpr.app r ((coefficientRuleMap (I := I) (RingHom.id R)).onParameter r p)
          (fun j => (coefficientRuleMap (I := I) (RingHom.id R)).expression (children j)) =
        RuleExpr.app r p children
      have parameter :
          (coefficientRuleMap (I := I) (RingHom.id R)).onParameter r p = p := by
        cases r <;> rfl
      rw [parameter]
      exact congrArg (RuleExpr.app r p) (funext ih)

/-- Composition of coefficient homomorphisms preserves the actual whole
expression tree, so its later comparison-word coherences use the same data. -/
theorem coefficientRuleMap_expression_comp (f : R →+* S) (g : S →+* T)
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t) :
    (coefficientRuleMap (I := I) g).expression ((coefficientRuleMap f).expression e) =
      (coefficientRuleMap (I := I) (g.comp f)).expression e := by
  induction e with
  | app r p children ih =>
      change RuleExpr.app r
          ((coefficientRuleMap (I := I) g).onParameter r
            ((coefficientRuleMap (I := I) f).onParameter r p))
          (fun j => (coefficientRuleMap (I := I) g).expression
            ((coefficientRuleMap (I := I) f).expression (children j))) =
        RuleExpr.app r ((coefficientRuleMap (I := I) (g.comp f)).onParameter r p)
          (fun j => (coefficientRuleMap (I := I) (g.comp f)).expression (children j))
      have parameter : (coefficientRuleMap (I := I) g).onParameter r
          ((coefficientRuleMap (I := I) f).onParameter r p) =
          (coefficientRuleMap (I := I) (g.comp f)).onParameter r p := by
        cases r <;> rfl
      rw [parameter]
      exact congrArg (RuleExpr.app r _) (funext ih)

/-- On every target algebra, the transported arithmetic expression evaluates
as the original expression after the actual scalar-restriction instance. -/
theorem coefficientRuleMap_aeval (f : R →+* S)
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t)
    (U : Type u) [CommRing U] [Algebra S U] (x : I → U) :
    letI : Algebra R U := Algebra.compHom U f
    MvPolynomial.aeval x (evaluate ((coefficientRuleMap f).expression e)) =
      MvPolynomial.aeval x (evaluate e) := by
  letI : Algebra R U := Algebra.compHom U f
  rw [coefficientRuleMap_evaluate]
  change eval₂ (algebraMap S U) x (MvPolynomial.map f (evaluate e)) =
    eval₂ ((algebraMap S U).comp f) x (evaluate e)
  exact eval₂_map f x (algebraMap S U) (evaluate e)

/-- The final degree condition survives every coefficient map because the
whole polynomial map has support contained in the original support. -/
def coefficientBoundedExpression (f : R →+* S) (d : ℕ) (e : BoundedExpression R I d) :
    BoundedExpression S I d :=
  ⟨(coefficientRuleMap f).expression e.val, by
    rw [coefficientRuleMap_evaluate]
    exact map_mem_restrictTotalDegree f e.property⟩

variable [Finite I]

/-- All prescribed original monomial coordinates transport entry by entry;
no flatness, injectivity, nonzero-ring or positive-degree premise is used. -/
theorem boundedCoefficients_coefficientBoundedExpression
    (f : R →+* S) (d : ℕ) (e : BoundedExpression R I d) :
    boundedCoefficients d (coefficientBoundedExpression f d e) =
      fun ν => f (boundedCoefficients d e ν) := by
  funext ν
  change (boundedPolynomialEquiv S I d).symm
      (⟨evaluate ((coefficientRuleMap f).expression e.val),
        (coefficientBoundedExpression f d e).property⟩ : MvPolynomial.restrictTotalDegree I S d) ν =
    f ((boundedPolynomialEquiv R I d).symm ⟨evaluate e.val, e.property⟩ ν)
  rw [boundedPolynomialEquiv_symm_apply, boundedPolynomialEquiv_symm_apply]
  change coeff ν.val (evaluate ((coefficientRuleMap f).expression e.val)) =
    f (coeff ν.val (evaluate e.val))
  exact (congrArg (MvPolynomial.coeff ν.val) (coefficientRuleMap_evaluate f e.val)).trans
    (MvPolynomial.coeff_map f (evaluate e.val) ν.val)

/-- Transporting a quoted bounded array and quoting the transported array
give the same full polynomial normal form, including any vanished entries. -/
theorem coefficientRuleMap_quoteBounded (f : R →+* S) (d : ℕ)
    (c : BoundedMonomial I d → R) :
    evaluate ((coefficientRuleMap f).expression (quoteBounded d c).val) =
      evaluate (quoteBounded d (fun ν => f (c ν))).val := by
  calc
    evaluate ((coefficientRuleMap f).expression (quoteBounded d c).val) =
        MvPolynomial.map f (boundedPolynomialEquiv R I d c).val :=
      coefficientRuleMap_quote f (boundedPolynomialEquiv R I d c).val
    _ = (boundedPolynomialEquiv S I d (fun ν => f (c ν))).val :=
      boundedPolynomialEquiv_map I d f c
    _ = evaluate (quoteBounded d (fun ν => f (c ν))).val := (evaluate_quote _).symm

end SHIGURE.ConstrainedChanges.PolynomialExpressionRules
