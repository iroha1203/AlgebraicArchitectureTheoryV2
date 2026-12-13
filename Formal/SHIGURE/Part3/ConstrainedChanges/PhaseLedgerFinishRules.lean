import Formal.SHIGURE.Part3.ConstrainedChanges.PathExamples
import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules

/-! # The actual finish rule of Example 8.15

## Implementation notes

The coefficient leaf writes all three named inputs. The unary rule writes the
finish primitive and checks closure for the Busy state Law read from that very
primitive. Raw records store arbitrary coordinate polynomials, so the permitted
affine formula and closure are independent tests on records. Polynomial equality
expresses agreement over all coefficient rings and inputs, including over the
polynomial ring at its variables. A comparison retains the actual coordinate
isomorphisms and their fixed-frame conditions.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory

variable (R : Type u) [CommRing R]

/-- Raw records retain the named inputs and both coordinate polynomials of the
written finish. They can contain arbitrary polynomials in the three fixed inputs. -/
@[ext] structure FinishRecord (R : Type u) [CommRing R] where
  parameters : Parameters R
  finishPolynomial : Fin 2 → MvPolynomial (Fin 3) R

/-- Evaluate the written coordinate polynomials on the ambient Busy carrier `R × R × R`. -/
def FinishRecord.finishOp {R : Type u} [CommRing R]
    (x : FinishRecord R) (z : AmbientBusy R) : Idle R :=
  let atInput : Fin 3 → R := ![z.1, z.2.1, z.2.2]
  (MvPolynomial.eval₂ (RingHom.id R) atInput (x.finishPolynomial 0),
   MvPolynomial.eval₂ (RingHom.id R) atInput (x.finishPolynomial 1))

/-- Equality of written coordinates is exactly agreement at every input after
every coefficient map, including the universal input over the polynomial ring. -/
theorem FinishRecord.polynomials_eq_iff {x y : FinishRecord R} :
    x.finishPolynomial = y.finishPolynomial ↔
      ∀ (S : Type u) [CommRing S] (f : R →+* S) (z : Fin 3 → S) (j : Fin 2),
        MvPolynomial.eval₂ f z (x.finishPolynomial j) =
          MvPolynomial.eval₂ f z (y.finishPolynomial j) := by
  constructor
  · intro h S _ f z j
    rw [h]
  · intro h
    funext j
    simpa only [MvPolynomial.eval₂_eta] using
      h (MvPolynomial (Fin 3) R) MvPolynomial.C MvPolynomial.X j

/-- The generated Busy Law is the actual observation difference of the written primitive. -/
def FinishRecord.residual (x : FinishRecord R) (z : AmbientBusy R) : R :=
  readIdle R (x.finishOp z) - readBusy R z

/-- Test closure under `begin` and every Busy `apply` using the actual finish residual. -/
def FinishRecord.Closed (x : FinishRecord R) : Prop :=
  (∀ y : Idle R, x.residual R (begin R y) = 0) ∧
  ∀ (a : R) (z : AmbientBusy R), x.residual R z = 0 →
    x.residual R (applyBusy R x.parameters a z) = 0

/-- Write the original affine-interpolation finish, retaining `rho` even when `mu = 0`. -/
def writeFinish (p : Parameters R) : FinishRecord R :=
  ⟨p, ![MvPolynomial.X 0 + MvPolynomial.C p.mu * MvPolynomial.X 2,
    MvPolynomial.X 1 - MvPolynomial.C p.mu *
      ((1 - MvPolynomial.C p.rho) * MvPolynomial.X 1 + MvPolynomial.C p.rho * MvPolynomial.X 2)]⟩

/-- Identify evaluation of the written record with the original finish at every ambient Busy input. -/
@[simp] theorem writeFinish_finishOp (p : Parameters R) (z : AmbientBusy R) :
    (writeFinish R p).finishOp z = finish R p z := by
  simp [FinishRecord.finishOp, writeFinish, finish]

/-- The actual observation difference of the generated primitive is the Busy Law. -/
theorem writeFinish_residual (p : Parameters R) (z : AmbientBusy R) :
    (writeFinish R p).residual R z = law R p z := by
  rw [FinishRecord.residual, writeFinish_finishOp]
  exact read_finish R p z

/-- Closure in the real application domain is exactly closure of the actual phase system. -/
theorem writeFinish_closed_iff (p : Parameters R) :
    (writeFinish R p).Closed R ↔ Closed R p := by
  constructor
  · intro h a z hz
    exact (writeFinish_residual R p _).symm.trans
      (h.2 a z ((writeFinish_residual R p z).trans hz))
  · intro h
    refine ⟨fun y => (writeFinish_residual R p _).trans (law_begin R p y), ?_⟩
    intro a z hz
    exact (writeFinish_residual R p _).trans (h a z ((writeFinish_residual R p z).symm.trans hz))

/-- The generated closure guard, derived from the primitive observation difference. -/
theorem writeFinish_guard_iff (p : Parameters R) :
    (writeFinish R p).Closed R ↔ p.mu * p.delta * (1 - p.rho) = 0 :=
  (writeFinish_closed_iff R p).trans (closed_iff R p)

/-- The written operation passes the observation-difference test even before closure is imposed. -/
theorem writeFinish_observation (p : Parameters R) (z : Busy R p) :
    readIdle R ((writeFinish R p).finishOp z.val) = readBusy R z.val :=
  sub_eq_zero.mp ((writeFinish_residual R p z.val).trans z.property)

/-- An independent semantic record uses the permitted finish formula and passes closure. -/
def FinishRecord.Allowed (x : FinishRecord R) : Prop :=
  x.finishPolynomial = (writeFinish R x.parameters).finishPolynomial ∧ x.Closed R

/-- A semantic record with the permitted formula is the record written from its inputs. -/
theorem FinishRecord.eq_written (x : FinishRecord R) (hx : x.Allowed R) :
    x = writeFinish R x.parameters := FinishRecord.ext rfl hx.1

/-- Actual comparisons on the three fixed carriers in Example 8.15. The recorded
coordinates, all input coefficients and the original finish operation are respected. -/
@[ext] structure FinishComparison (R : Type u) [CommRing R] (x y : FinishRecord R) where
  idle : Idle R ≃ Idle R
  busy : AmbientBusy R ≃ AmbientBusy R
  atomic : R ≃ R
  idle_fixed : ∀ z, idle z = z
  busy_fixed : ∀ z, busy z = z
  atomic_fixed : ∀ z, atomic z = z
  parameters : x.parameters = y.parameters
  finishPolynomial : x.finishPolynomial = y.finishPolynomial

/-- The comparison squares for the actual projections to the single ledger. -/
theorem FinishComparison.projection_comm {x y : FinishRecord R} (f : FinishComparison R x y) :
    (∀ z, f.atomic (readIdle R z) = readIdle R (f.idle z)) ∧
    ∀ z, f.atomic (readBusy R z) = readBusy R (f.busy z) := by
  exact ⟨fun z => by rw [f.atomic_fixed, f.idle_fixed],
    fun z => by rw [f.atomic_fixed, f.busy_fixed]⟩

/-- Fixed coordinates and comparison of both written polynomials determine the record. -/
theorem FinishComparison.record_eq {x y : FinishRecord R} (f : FinishComparison R x y) : x = y :=
  FinishRecord.ext f.parameters f.finishPolynomial

/-- The written-coordinate comparison commutes with actual finish evaluation. -/
theorem FinishComparison.finish_comm {x y : FinishRecord R} (f : FinishComparison R x y)
    (z : AmbientBusy R) : f.idle (x.finishOp z) = y.finishOp (f.busy z) := by
  rw [f.idle_fixed, f.busy_fixed, f.record_eq R]

/-- The inverse construction uses identity coordinate maps. -/
def FinishComparison.ofEq {x y : FinishRecord R} (h : x = y) : FinishComparison R x y := by
  subst y
  exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    rfl, rfl⟩

/-- The coordinate requirements determine all comparisons. -/
instance {x y : FinishRecord R} : Subsingleton (FinishComparison R x y) := by
  constructor
  intro f g
  apply FinishComparison.ext
  · exact Equiv.ext fun z => (f.idle_fixed z).trans (g.idle_fixed z).symm
  · exact Equiv.ext fun z => (f.busy_fixed z).trans (g.busy_fixed z).symm
  · exact Equiv.ext fun z => (f.atomic_fixed z).trans (g.atomic_fixed z).symm

/-- All former fixed-coordinate comparisons between permitted operations lift
to the polynomial records. Equality of the three parameters forces equality
of the two independently tested permitted coordinate polynomials. -/
def FinishComparison.ofAllowedCoordinates {x y : FinishRecord R}
    (hx : x.Allowed R) (hy : y.Allowed R)
    (idle : Idle R ≃ Idle R) (busy : AmbientBusy R ≃ AmbientBusy R) (atomic : R ≃ R)
    (idle_fixed : ∀ z, idle z = z) (busy_fixed : ∀ z, busy z = z)
    (atomic_fixed : ∀ z, atomic z = z) (parameters : x.parameters = y.parameters) :
    FinishComparison R x y :=
  ⟨idle, busy, atomic, idle_fixed, busy_fixed, atomic_fixed, parameters,
    hx.1.trans ((congrArg (fun p => (writeFinish R p).finishPolynomial) parameters).trans hy.1.symm)⟩

/-- The raw output groupoid composes the actual fixed-coordinate comparisons. -/
instance : Groupoid (FinishRecord R) where
  Hom := FinishComparison R
  id _ := FinishComparison.ofEq R rfl
  comp f g := FinishComparison.ofEq R ((f.record_eq R).trans (g.record_eq R))
  inv f := FinishComparison.ofEq R (f.record_eq R).symm
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

/-- Every actual self-comparison is the identity, as required by the fixed coordinates. -/
theorem finish_comparison_eq_id (x : FinishRecord R) (f : x ⟶ x) : f = 𝟙 x :=
  (inferInstanceAs (Subsingleton (FinishComparison R x x))).elim _ _

/-- Rule types for Example 8.15. Distinguishing the coefficient leaf from the output record types
the unary rule that constructs the finish primitive. -/
inductive FinishKind where | coefficients | record

/-- The original declarations are a coefficient leaf and the finish-writing rule. -/
inductive FinishSymbol where | coefficients | write

/-- Typed syntax for the two original rules in Definition 8.1. -/
def finishRuleShape : RuleShape where
  TypeName := FinishKind
  outputType := .record
  Rule := FinishSymbol
  arity | .coefficients => 0 | .write => 1
  inputType | .coefficients, i => i.elim0 | .write, _ => .coefficients
  resultType | .coefficients => .coefficients | .write => .record

/-- The write rule has the actual rule-specific domain computed from its output primitive. -/
def finishRuleData : RuleData finishRuleShape where
  Data | .coefficients => Parameters R | .record => FinishRecord R
  Parameter | .coefficients => Parameters R | .write => PUnit
  domain
    | .coefficients => Set.univ
    | .write => {x | (writeFinish R (x.2 (0 : Fin 1))).Closed R}
  interpret
    | .coefficients, x => x.val.1
    | .write, x => writeFinish R (x.val.2 (0 : Fin 1))

/-- The output carrier uses the groupoid of actual finish-record comparisons. -/
instance : Groupoid ((finishRuleData R).Data finishRuleShape.outputType) :=
  inferInstanceAs (Groupoid (FinishRecord R))

/-- Use the nullary rule of Definition 8.1 to supply the three independent coefficients for the
finish expression in Example 8.15. -/
private def coefficientLeaf (p : Parameters R) : RuleExpr (finishRuleData R) FinishKind.coefficients :=
  RuleExpr.app (R := finishRuleData R) FinishSymbol.coefficients p (fun i => i.elim0)

/-- The coefficient rule has unrestricted domain, so its leaf supplies exactly the named input to
the finish rule of Example 8.15. -/
private theorem coefficientLeaf_evaluates (p : Parameters R) :
    RuleEvaluates (coefficientLeaf R p) p :=
  RuleEvaluates.app (R := finishRuleData R) FinishSymbol.coefficients p
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (Set.mem_univ _)

/-- Name every input coefficient and write the finish primitive from that leaf. -/
def finishExpression (p : Parameters R) : RuleExpr (finishRuleData R) finishRuleShape.outputType :=
  RuleExpr.app (R := finishRuleData R) FinishSymbol.write PUnit.unit (fun _ => coefficientLeaf R p)

/-- Closure constructs a genuine bottom-up evaluation in the original typed rules. -/
theorem finishExpression_evaluates (p : Parameters R) (h : (writeFinish R p).Closed R) :
    RuleEvaluates (finishExpression R p) (writeFinish R p) :=
  RuleEvaluates.app (R := finishRuleData R) FinishSymbol.write PUnit.unit
    (fun _ => coefficientLeaf R p) (fun _ => p) (fun _ => coefficientLeaf_evaluates R p) h

/-- The original rule expression is defined precisely at the derived residual equation. -/
theorem finishExpression_defined_iff (p : Parameters R) :
    (∃ x, RuleEvaluates (finishExpression R p) x) ↔ p.mu * p.delta * (1 - p.rho) = 0 := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨values, hd, he, _⟩ :=
      (ruleEvaluates_app_iff (R := finishRuleData R) FinishSymbol.write PUnit.unit
        (fun _ => coefficientLeaf R p) x).mp hx
    have hvalue : values (0 : Fin 1) = p :=
      ruleEvaluates_unique (he (0 : Fin 1)) (coefficientLeaf_evaluates R p)
    change (writeFinish R (values (0 : Fin 1))).Closed R at hd
    rw [hvalue] at hd
    exact (writeFinish_guard_iff R p).mp hd
  · intro h
    exact ⟨writeFinish R p, finishExpression_evaluates R p ((writeFinish_guard_iff R p).mpr h)⟩

/-- The semantic predicate tests the permitted primitive and closure independently. -/
def finishAdmissible : AdmissibleData (finishRuleData R)
  | .coefficients => Set.univ
  | .record => {x | x.Allowed R}

/-- The raw comparison preserves the independent output check. -/
theorem finish_comparisonInvariant : ComparisonInvariant (finishRuleData R) (finishAdmissible R) := by
  intro x y f
  change FinishComparison R x y at f
  rw [f.record_eq R]

/-- Local soundness uses the actual closure check at the write application. -/
theorem finish_locallySound : LocallySound (finishRuleData R) (finishAdmissible R) := by
  intro rule p x hd _
  cases rule with
  | coefficients => exact Set.mem_univ _
  | write => exact ⟨rfl, hd⟩

/-- The comparison generator is every real comparison of original rule outputs.
Parallel words are identified because those fixed-coordinate comparisons are unique. -/
def finishPresentation : RulePresentation (finishRuleData R) where
  graph := RuleComparisonGraph.recordArrows _
  relation := fun _ _ _ _ => True

/-- The parallel-word relation evaluates to equality of the coordinate comparisons. -/
theorem finish_relationsSound : RelationsSound (finishPresentation R) := by
  intro x y f g _
  exact (inferInstanceAs (Subsingleton (FinishComparison R
    ((finishPresentation R).graph.freeEvaluation.obj x)
    ((finishPresentation R).graph.freeEvaluation.obj y)))).elim _ _

/-- The actual syntax-to-semantics functor of Proposition 8.2. -/
def finishEvaluation := evaluationFunctor (finishPresentation R) (finishAdmissible R)
  (finish_locallySound R) (finish_relationsSound R)

/-- The full groupoid of independent admitted output records for the same original rules. -/
abbrev FinishAdmitted := AdmissibleGroupoid (finishRuleData R) (finishAdmissible R)

/-- Evaluation reads the parameters, the closed phase system, and every preserved word. -/
def FinishAdmitted.toCandidate (x : FinishAdmitted R) : Candidate R := by
  have allowed : FinishRecord.Allowed R x.obj := x.property
  have hx := FinishRecord.eq_written R x.obj allowed
  have hc : (writeFinish R x.obj.parameters).Closed R := by
    rw [← hx]
    exact allowed.2
  exact ⟨x.obj.parameters, (closed_all_words_iff R _).mpr ((writeFinish_guard_iff R _).mp hc)⟩

/-- Construct an admitted independent record from the phase candidate, including every parameter. -/
def FinishAdmitted.ofCandidate (p : Candidate R) : FinishAdmitted R :=
  ⟨writeFinish R p.val, rfl, (writeFinish_closed_iff R p.val).mpr p.property.1⟩

/-- The independent records recover exactly the actual phase candidates of Example 8.15. -/
def finishAdmittedEquiv : FinishAdmitted R ≃ Candidate R where
  toFun := FinishAdmitted.toCandidate R
  invFun := FinishAdmitted.ofCandidate R
  left_inv x := by
    apply ObjectProperty.FullSubcategory.ext
    exact (FinishRecord.eq_written R x.obj x.property).symm
  right_inv _ := Subtype.ext rfl

/-- The actually evaluated primitive of an admitted record is the original phase system's finish. -/
theorem FinishAdmitted.finish_eq (x : FinishAdmitted R) :
    x.obj.finishOp = finish R (x.toCandidate R).val := by
  funext z
  change x.obj.finishOp z = finish R x.obj.parameters z
  exact (congrArg (fun y : FinishRecord R => y.finishOp z)
    (FinishRecord.eq_written R x.obj x.property)).trans (writeFinish_finishOp R x.obj.parameters z)

/-- Canonical synthesis uses the actual coefficient leaf and the original write rule. -/
def finishSyntaxOfCandidate (p : Candidate R) : SyntaxGroupoid (finishPresentation R) :=
  ⟨⟨⟨⟨finishExpression R p.val, writeFinish R p.val,
    finishExpression_evaluates R p.val ((writeFinish_closed_iff R p.val).mpr p.property.1)⟩⟩⟩⟩

/-- Actual closed-rule evaluation recovers the represented primitive and its named parameters. -/
theorem finishEvaluation_synthesized (p : Candidate R) :
    ((finishEvaluation R).obj (finishSyntaxOfCandidate R p)).obj = writeFinish R p.val :=
  (RuleCandidate.eval_eq_iff _ _).mpr
    (finishExpression_evaluates R p.val ((writeFinish_closed_iff R p.val).mpr p.property.1))

/-- All original candidates and comparisons are recovered by the actual rule evaluation. -/
theorem finishEvaluation_isEquivalence : (finishEvaluation R).IsEquivalence := by
  letI : (finishEvaluation R).Faithful := ⟨fun {x y} {f g} _ =>
    Quot.inductionOn f (fun f' => Quot.inductionOn g (fun g' =>
      CategoryTheory.Quotient.sound (finishPresentation R).relation (by trivial)))⟩
  letI : (finishEvaluation R).Full := ⟨fun {x y} f => by
    let m : (finishPresentation R).graph.Edge x.as.as.candidate y.as.as.candidate := f.hom
    let word : x.as ⟶ y.as :=
      (Quiver.FreeGroupoid.of (RuleVertex (finishPresentation R).graph)).map
        (X := x.as.as) (Y := y.as.as) m
    refine ⟨(CategoryTheory.Quotient.functor (finishPresentation R).relation).map word, ?_⟩
    apply ObjectProperty.hom_ext
    exact (inferInstanceAs (Subsingleton (FinishComparison R
      ((finishEvaluation R).obj x).obj ((finishEvaluation R).obj y).obj))).elim _ _⟩
  letI : (finishEvaluation R).EssSurj := Functor.essSurj_of_surj (F := finishEvaluation R) (by
    intro x
    let p := FinishAdmitted.toCandidate R x
    refine ⟨finishSyntaxOfCandidate R p, ObjectProperty.FullSubcategory.ext ?_⟩
    exact (finishEvaluation_synthesized R p).trans (FinishRecord.eq_written R x.obj x.property).symm)
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The affine-interpolation rule accepts the repaired finish at every coefficient algebra. -/
theorem finish_repaired_defined (delta mu : R) :
    ∃ x, RuleEvaluates (finishExpression R ⟨delta, mu, 1⟩) x :=
  (finishExpression_defined_iff R _).mpr (by simp)

/-- The old finish with both coefficients one still fails the original write domain over the rationals. -/
theorem finish_old_rejected : ¬ ∃ x, RuleEvaluates (finishExpression ℚ ⟨1, 1, 0⟩) x := by
  rw [finishExpression_defined_iff]
  norm_num

end SHIGURE.ConstrainedChanges.PhaseLedger
