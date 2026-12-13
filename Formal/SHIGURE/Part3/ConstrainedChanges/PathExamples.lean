import Formal.SHIGURE.Part3.ConstrainedChanges.PathConstantTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NaturalStateTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.MonicTransportFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.GeneralChangePaths
import Formal.SHIGURE.Part3.SemanticChanges.OperationWordExamples
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Phase-state laws and recovered repair formulas (Examples 8.14–8.15)

## Implementation notes

The three named parameters are independent data. The condition for all
operations to close on the state-law solution sets is derived separately.
The coordinate rings use ordinary polynomial rings and localization away
from the product of the two invertible parameters; this is the standard
presentation of the two-variable Laurent polynomial ring and its quotient.
Closure and scheme emptiness hold over every ring. Excluding points over a
nonzero test algebra and distinguishing the named values zero and one
use nontriviality.
-/

universe u

namespace SHIGURE.ConstrainedChanges.PhaseLedger

open CategoryTheory SHIGURE.SemanticChanges AlgebraicGeometry

variable (R : Type u) [CommRing R]

/-- Example 8.15: named parameters, with no admissibility condition built in. -/
@[ext] structure Parameters where
  /-- Fraction sent to the second ledger. -/
  delta : R
  /-- Compaction coefficient. -/
  mu : R
  /-- Recovered affine-interpolation coefficient. -/
  rho : R

/-- State space for Examples 8.14–8.15. The two ledger balances supply the input to begin before
introducing the auxiliary busy coordinate. -/
abbrev Idle := R × R

/-- Ambient busy states retain the previously acquired value. -/
abbrev AmbientBusy := R × R × R

/-- The state-law residual linked to the actual finish formula. -/
def law (p : Parameters R) (x : AmbientBusy R) : R :=
  p.mu * (1 - p.rho) * (x.2.2 - x.2.1)

/-- Busy states are actual solutions of the named residual. -/
def Busy (p : Parameters R) := {x : AmbientBusy R // law R p x = 0}

/-- Acquiring a snapshot, with its source and target phase. -/
def begin (x : Idle R) : AmbientBusy R := (x.1, x.2, x.2)

/-- Update for Example 8.14. The coefficient delta splits an external input between the two balances
for comparison with the busy update. -/
def applyIdle (p : Parameters R) (a : R) (x : Idle R) : Idle R :=
  (x.1 + (1 - p.delta) * a, x.2 + p.delta * a)

/-- Busy application preserves the acquired snapshot coordinate. -/
def applyBusy (p : Parameters R) (a : R) (x : AmbientBusy R) : AmbientBusy R :=
  (x.1 + (1 - p.delta) * a, x.2.1 + p.delta * a, x.2.2)

/-- The permitted affine family of finish formulas, before imposing evaluation. -/
def finish (p : Parameters R) (x : AmbientBusy R) : Idle R :=
  (x.1 + p.mu * x.2.2, x.2.1 - p.mu * ((1 - p.rho) * x.2.1 + p.rho * x.2.2))

/-- Observation for Example 8.14. Summing the balances measures the net update independently of how
delta distributes the input. -/
def readIdle (x : Idle R) : R := x.1 + x.2

/-- The busy observation omits only the stored snapshot. -/
def readBusy (x : AmbientBusy R) : R := x.1 + x.2.1

/-- Substitution lemma for Example 8.15. Initializing the auxiliary coordinate to the second balance
annihilates the busy residual for every parameter choice. -/
theorem law_begin (p : Parameters R) (x : Idle R) : law R p (begin R x) = 0 := by
  simp [law, begin]

/-- Example 8.15, second primitive substitution; this derives the coefficient residual. -/
theorem law_apply (p : Parameters R) (a : R) (x : AmbientBusy R) :
    law R p (applyBusy R p a x) = law R p x - p.mu * p.delta * (1 - p.rho) * a := by
  dsimp [law, applyBusy]
  ring

/-- Example 8.15, third primitive substitution: finish's observation difference. -/
theorem read_finish (p : Parameters R) (x : AmbientBusy R) :
    readIdle R (finish R p x) - readBusy R x = law R p x := by
  dsimp [law, readIdle, readBusy, finish]
  ring

/-- The closure predicate is imposed on the actual solution set, independently
of its polynomial characterization. -/
def Closed (p : Parameters R) : Prop :=
  ∀ (a : R) (x : AmbientBusy R), law R p x = 0 → law R p (applyBusy R p a x) = 0

/-- Example 8.15: necessary and sufficient closure, derived also from input `1`
at the zero acquired state. No nontrivial-ring premise is needed. -/
theorem closed_iff (p : Parameters R) : Closed R p ↔ p.mu * p.delta * (1 - p.rho) = 0 := by
  constructor
  · intro hc
    have h := hc 1 (begin R (0, 0)) (law_begin R p (0, 0))
    rw [law_apply, law_begin, mul_one, zero_sub, neg_eq_zero] at h
    exact h
  · intro h a x hx
    rw [law_apply, hx, h, zero_mul, sub_zero]

/-- The named state sorts, preserving the distinct idle and busy declarations. -/
inductive Phase (R : Type u) : Type u where
  | idle
  | busy

/-- Original named phase operations and their external inputs. -/
inductive Operation : Phase R → Phase R → Type u where
  | begin : Operation .idle .busy
  | applyIdle (a : R) : Operation .idle .idle
  | applyBusy (a : R) : Operation .busy .busy
  | finish : Operation .busy .idle

/-- Typed words use the same mathlib quiver API as Theorem 7.2. -/
instance phaseQuiver : Quiver.{u} (Phase R) := ⟨Operation R⟩

/-- The actual state system, with partiality expressing a failed closure law.
Under `Closed` every displayed operation is defined on all its source states. -/
def system (p : Parameters R) : @PartialSystem (Phase R) (phaseQuiver R) where
  State s := match s with | .idle => Idle R | .busy => Busy R p
  step e x := match e, x with
    | .begin, x => Part.some ⟨begin R x, law_begin R p x⟩
    | .applyIdle a, x => Part.some (applyIdle R p a x)
    | .applyBusy a, x => Part.assert (law R p (applyBusy R p a x.val) = 0)
        (fun hx => Part.some ⟨applyBusy R p a x.val, hx⟩)
    | .finish, x => Part.some (finish R p x.val)

/-- All phase operations translate to the single ledger; begin/finish are empty. -/
def translation : @WordTranslation (Phase R) (Ledger.AtomicSort R) (phaseQuiver R) (Ledger.atomicQuiver R) where
  onSort _ := Ledger.AtomicSort.state
  onEdge e := match e with
    | .begin => .nil
    | .finish => .nil
    | .applyIdle a => (.nil : @Quiver.Path (Ledger.AtomicSort R) (Ledger.atomicQuiver R)
        Ledger.AtomicSort.state Ledger.AtomicSort.state).cons a
    | .applyBusy a => (.nil : @Quiver.Path (Ledger.AtomicSort R) (Ledger.atomicQuiver R)
        Ledger.AtomicSort.state Ledger.AtomicSort.state).cons a

/-- The comparison reads the same balance at either phase. -/
def projection (p : Parameters R) : StateMap (translation R) (system R p) (Ledger.atomic R) where
  mapState s x := match s, x with
    | .idle, x => readIdle R x
    | .busy, x => readBusy R x.val

/-- Theorem 7.2 applies to the actual named operations, including empty words. -/
theorem projection_forward (p : Parameters R) : ForwardSimulation (projection R p) := by
  intro s t e x hx
  cases e with
  | begin => exact ⟨True.intro, rfl⟩
  | applyIdle a =>
    refine ⟨⟨True.intro, True.intro⟩, ?_⟩
    change (x.1 + (1 - p.delta) * a) + (x.2 + p.delta * a) = (x.1 + x.2) + a
    ring
  | applyBusy a =>
    refine ⟨⟨True.intro, True.intro⟩, ?_⟩
    change (x.val.1 + (1 - p.delta) * a) + (x.val.2.1 + p.delta * a) =
      (x.val.1 + x.val.2.1) + a
    ring
  | finish =>
    refine ⟨True.intro, ?_⟩
    change readIdle R (finish R p x.val) = readBusy R x.val
    exact sub_eq_zero.mp ((read_finish R p x.val).trans x.property)

/-- Under the coefficient equation no named operation fails its domain check. -/
theorem system_total_iff (p : Parameters R) :
    (∀ {s t : Phase R} (e : @Quiver.Hom (Phase R) (phaseQuiver R) s t)
      (x : (system R p).State s), ((system R p).step e x).Dom) ↔ Closed R p := by
  constructor
  · intro total a x hx
    exact (total (Operation.applyBusy a) ⟨x, hx⟩).1
  · intro closed s t e x
    cases e with
    | begin => exact True.intro
    | applyIdle _ => exact True.intro
    | applyBusy a => exact ⟨closed a x.val x.property, True.intro⟩
    | finish => exact True.intro

/-- Totality on the named operations makes every original partial execution defined. -/
private theorem phase_run_dom (p : Parameters R) (closed : Closed R p) {s t : Phase R}
    (w : @Quiver.Path (Phase R) (phaseQuiver R) s t) (x : (system R p).State s) :
    ((system R p).run w x).Dom := by
  induction w with
  | nil => exact True.intro
  | cons w e ih =>
    exact ⟨ih, ((system_total_iff R p).mpr closed) e (((system R p).run w x).get ih)⟩

/-- The target execution is total at every initial balance. -/
private theorem atomic_run_defined {s t : Ledger.AtomicSort R}
    (w : @Quiver.Path (Ledger.AtomicSort R) (Ledger.atomicQuiver R) s t) (x : R) :
    ((Ledger.atomic R).run w x).Dom := by
  induction w with
  | nil => exact True.intro
  | cons _ _ ih => exact ⟨ih, True.intro⟩

/-- The target ledger executes every finite translated word at zero. -/
theorem atomic_run_dom (w : @Quiver.Path (Ledger.AtomicSort R) (Ledger.atomicQuiver R)
    Ledger.AtomicSort.state Ledger.AtomicSort.state) : ((Ledger.atomic R).run w (0 : R)).Dom := by
  exact atomic_run_defined R w 0

/-- An atomic word updates a balance by exactly its accumulated input at zero. -/
private theorem atomic_run_value {s t : Ledger.AtomicSort R}
    (w : @Quiver.Path (Ledger.AtomicSort R) (Ledger.atomicQuiver R) s t) (x : R)
    (hx : ((Ledger.atomic R).run w x).Dom) (hz : ((Ledger.atomic R).run w (0 : R)).Dom) :
    (show R from ((Ledger.atomic R).run w x).get hx) =
      x + (show R from ((Ledger.atomic R).run w (0 : R)).get hz) := by
  induction w with
  | nil => exact (add_zero x).symm
  | cons w a ih =>
    change (show R from ((Ledger.atomic R).run w x).get hx.1) + (show R from a) =
      x + ((show R from ((Ledger.atomic R).run w (0 : R)).get hz.1) + (show R from a))
    rw [ih hx.1 hz.1, add_assoc]

/-- Example 8.15(1): the actual closure and all-word preservation property,
not a polynomial equation chosen as the definition of admissibility. -/
def AllWordsPreserved (p : Parameters R) : Prop :=
  ∀ {s t : Phase R} (w : @Quiver.Path (Phase R) (phaseQuiver R) s t)
    (x : (system R p).State s),
    ((system R p).run w x).Dom ∧
    ∀ hx : ((system R p).run w x).Dom,
      (show R from (projection R p).mapState t (((system R p).run w x).get hx)) =
        (show R from (projection R p).mapState s x) +
          (show R from ((Ledger.atomic R).run ((translation R).word w) (0 : R)).get
            (atomic_run_dom R _))

/-- Example 8.15(1): the full semantic condition is equivalent to the derived residual. -/
theorem closed_all_words_iff (p : Parameters R) :
    (Closed R p ∧ AllWordsPreserved R p) ↔ p.mu * p.delta * (1 - p.rho) = 0 := by
  constructor
  · exact fun h => (closed_iff R p).mp h.1
  · intro h
    have closed := (closed_iff R p).mpr h
    refine ⟨closed, ?_⟩
    intro s t w x
    refine ⟨phase_run_dom R p closed w x, fun hx => ?_⟩
    exact (run_value (projection R p) (projection_forward R p) w x hx).trans
      (atomic_run_value R ((translation R).word w) _ _ _)

/-- Example 8.14 has the original finish rule, namely `rho = 0`. -/
def oldParameters (delta mu : R) : Parameters R := ⟨delta, mu, 0⟩

/-- Example 8.14: the old coefficient law ensures closure and all permitted words. -/
theorem old_all_words (delta mu : R) (h : mu * delta = 0) :
    Closed R (oldParameters R delta mu) ∧ AllWordsPreserved R (oldParameters R delta mu) := by
  exact (closed_all_words_iff R _).mpr (by simpa only [oldParameters, sub_zero, mul_one] using h)

/-- Example 8.14: all three coefficient points are legal. -/
theorem rational_coefficient_path_legal :
    (0 : ℚ) * 1 = 0 ∧ (0 : ℚ) * 0 = 0 ∧ (1 : ℚ) * 0 = 0 := by norm_num

/-- Example 8.14: retaining the same busy coordinates fails the final phase law. -/
theorem rational_busy_state_breaks :
    law ℚ (oldParameters ℚ 1 0) (0, 1, 0) = 0 ∧
    law ℚ (oldParameters ℚ 0 1) (0, 1, 0) = -1 ∧ (-1 : ℚ) ≠ 0 := by
  norm_num [law, oldParameters]

/-- Example 8.15(3): unit evaluation recovers the formula coefficient. -/
theorem coefficient_eq_one (p : Parameters R) (hd : IsUnit p.delta) (hm : IsUnit p.mu)
    (h : Closed R p) : p.rho = 1 := by
  exact (sub_eq_zero.mp ((hm.mul hd).mul_right_eq_zero.mp ((closed_iff R p).mp h))).symm

/-- The recovered busy law is identically zero on the entire ambient triple space. -/
theorem repaired_law (delta mu : R) (x : AmbientBusy R) :
    law R ⟨delta, mu, 1⟩ x = 0 := by simp [law]

/-- The recovered finish formula is read directly from the recovered parameter. -/
theorem repaired_finish (delta mu : R) (x : AmbientBusy R) :
    finish R ⟨delta, mu, 1⟩ x = (x.1 + mu * x.2.2, x.2.1 - mu * x.2.2) := by
  simp [finish]

/-- Example 8.15(4): the old law makes old and recovered finish agree on the old busy carrier. -/
theorem old_finish_eq_repaired (delta mu : R) (x : Busy R (oldParameters R delta mu)) :
    finish R (oldParameters R delta mu) x.val = finish R ⟨delta, mu, 1⟩ x.val := by
  have h : mu * (x.val.2.2 - x.val.2.1) = 0 := by simpa [law, oldParameters] using x.property
  rw [mul_sub, sub_eq_zero] at h
  rw [repaired_finish]
  simp [finish, oldParameters, h]

/-- The old busy carrier embeds into the repaired full carrier, with its actual coordinates. -/
def oldBusyInclusion (delta mu : R) : Busy R (oldParameters R delta mu) ↪ AmbientBusy R :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Parameter transport is the actual componentwise ring map. -/
def Parameters.map {S : Type u} [CommRing S] (f : R →+* S) (p : Parameters R) : Parameters S :=
  ⟨f p.delta, f p.mu, f p.rho⟩

/-- All primitive formulas, residuals, and recovered maps commute with coefficient change. -/
theorem coefficient_change_formulas {S : Type u} [CommRing S] (f : R →+* S)
    (p : Parameters R) (a : R) (x : AmbientBusy R) (y : Idle R) :
    law S (Parameters.map R f p) (f x.1, f x.2.1, f x.2.2) = f (law R p x) ∧
    applyBusy S (Parameters.map R f p) (f a) (f x.1, f x.2.1, f x.2.2) =
      (f (applyBusy R p a x).1, f (applyBusy R p a x).2.1, f (applyBusy R p a x).2.2) ∧
    finish S (Parameters.map R f p) (f x.1, f x.2.1, f x.2.2) =
      (f (finish R p x).1, f (finish R p x).2) ∧
    begin S (f y.1, f y.2) = (f (begin R y).1, f (begin R y).2.1, f (begin R y).2.2) ∧
    applyIdle S (Parameters.map R f p) (f a) (f y.1, f y.2) =
      (f (applyIdle R p a y).1, f (applyIdle R p a y).2) := by
  simp [law, applyBusy, finish, begin, applyIdle, Parameters.map]

variable (k : Type u) [CommRing k]

/-- Universal residual derived by primitive substitution, in named parameter order. -/
noncomputable def parameterResidual : MvPolynomial (Fin 3) k :=
  MvPolynomial.X 1 * MvPolynomial.X 0 * (1 - MvPolynomial.X 2)

/-- Coordinate ring of the candidate scheme in Example 8.15(2). -/
abbrev CandidateRing := MvPolynomial (Fin 3) k ⧸ Ideal.span {parameterResidual k}

/-- The complete affine candidate scheme, with its actual mathlib `Spec`. -/
noncomputable def candidateScheme : Scheme :=
  Scheme.Spec.obj (Opposite.op (CommRingCat.of (CandidateRing k)))

/-- Semantic candidates retain every named parameter and impose actual closure/words. -/
def Candidate := {p : Parameters R // Closed R p ∧ AllWordsPreserved R p}

/-- The ordered variable positions used for the three named parameters. -/
private def parameterCoordinates {X : Type u} (a b c : X) : Fin 3 → X :=
  Fin.cases a (Fin.cases b (fun _ => c))

/-- Simplify evaluation of the coordinate at zero to the first supplied value. -/
@[simp] private theorem parameterCoordinates_zero {X : Type u} (a b c : X) :
    parameterCoordinates a b c 0 = a := rfl

/-- Simplify evaluation of the coordinate at one to the second supplied value. -/
@[simp] private theorem parameterCoordinates_one {X : Type u} (a b c : X) :
    parameterCoordinates a b c 1 = b := rfl

/-- Simplify evaluation of the coordinate at two to the third supplied value. -/
@[simp] private theorem parameterCoordinates_two {X : Type u} (a b c : X) :
    parameterCoordinates a b c 2 = c := rfl

/-- A map killing the named residual kills its generated ideal. -/
private theorem vanish_span {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (p : A) (hp : f p = 0) : ∀ x, x ∈ Ideal.span {p} → f x = 0 := by
  have h : Ideal.span {p} ≤ RingHom.ker f :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr hp))
  exact fun x hx => RingHom.mem_ker.mp (h hx)

/-- The displayed universal residual is zero in the actual candidate ring. -/
private theorem residual_quotient_zero :
    Ideal.Quotient.mk (Ideal.span {parameterResidual k}) (parameterResidual k) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

/-- Evaluate all polynomial variables at the original named parameters. -/
private noncomputable def candidateAlgHom [Algebra k R] (p : Candidate R) : CandidateRing k →ₐ[k] R := by
  let f : MvPolynomial (Fin 3) k →ₐ[k] R :=
    MvPolynomial.aeval (parameterCoordinates p.val.delta p.val.mu p.val.rho)
  have hf : f (parameterResidual k) = 0 := by
    simpa only [f, parameterResidual, map_mul, map_sub, map_one, MvPolynomial.aeval_X,
      parameterCoordinates_zero, parameterCoordinates_one, parameterCoordinates_two] using
      (closed_all_words_iff R p.val).mp p.property
  exact Ideal.Quotient.liftₐ _ f (vanish_span f.toRingHom (parameterResidual k) hf)

/-- The quotient evaluation of Example 8.15 sends each variable to its named parameter. -/
private theorem candidateAlgHom_X [Algebra k R] (p : Candidate R) (j : Fin 3) :
    candidateAlgHom R k p (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      parameterCoordinates p.val.delta p.val.mu p.val.rho j := by
  rw [candidateAlgHom, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
  exact MvPolynomial.aeval_X (parameterCoordinates p.val.delta p.val.mu p.val.rho) j

/-- Read the three original named parameters from an affine point of Example 8.15. -/
private noncomputable def candidateOfAlgHom [Algebra k R] (f : CandidateRing k →ₐ[k] R) : Candidate R :=
  ⟨⟨f (Ideal.Quotient.mk _ (MvPolynomial.X 0)), f (Ideal.Quotient.mk _ (MvPolynomial.X 1)),
    f (Ideal.Quotient.mk _ (MvPolynomial.X 2))⟩, (closed_all_words_iff R _).mpr (by
    simpa only [parameterResidual, map_mul, map_sub, map_one, map_zero] using
      congrArg f (residual_quotient_zero k))⟩

/-- Reconstruction from affine algebra points is inverse to evaluation at the three parameters. -/
private noncomputable def candidatePointEquivalence [Algebra k R] :
    (CandidateRing k →ₐ[k] R) ≃ Candidate R where
  toFun := candidateOfAlgHom R k
  invFun := candidateAlgHom R k
  left_inv f := by
    apply Ideal.Quotient.algHom_ext k
    apply MvPolynomial.algHom_ext
    intro j
    change candidateAlgHom R k (candidateOfAlgHom R k f) (Ideal.Quotient.mk _ (MvPolynomial.X j)) =
      f (Ideal.Quotient.mk _ (MvPolynomial.X j))
    rw [candidateAlgHom_X]
    fin_cases j <;> rfl
  right_inv p := by
    apply Subtype.ext
    apply Parameters.ext
    · exact candidateAlgHom_X R k p 0
    · exact candidateAlgHom_X R k p 1
    · exact candidateAlgHom_X R k p 2

/-- Example 8.15(2): every candidate is recovered, and every affine point is a candidate. -/
theorem candidate_scheme_points [Algebra k R] :
    ∃ e : (CandidateRing k →ₐ[k] R) ≃ Candidate R,
      ∀ f, (e f).val.delta = f (Ideal.Quotient.mk _ (MvPolynomial.X 0)) ∧
        (e f).val.mu = f (Ideal.Quotient.mk _ (MvPolynomial.X 1)) ∧
        (e f).val.rho = f (Ideal.Quotient.mk _ (MvPolynomial.X 2)) := by
  exact ⟨candidatePointEquivalence R k, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Coordinate ring after evaluating both named coefficients to units. -/
abbrev UnitCandidateRing := Localization.Away
  (Ideal.Quotient.mk (Ideal.span {parameterResidual k})
    (MvPolynomial.X 0 * MvPolynomial.X 1))

/-- Standard two-dimensional Laurent coordinate ring, localized at delta times mu. -/
abbrev TorusRing := Localization.Away
  ((MvPolynomial.X 0 : MvPolynomial (Fin 2) k) * MvPolynomial.X 1)

/-- In Example 8.15, inverting the product of the first two coordinates
forces the third coordinate to one in any target of the residual equation. -/
private theorem evaluated_rho_eq_one {T : Type u} [CommRing T]
    (f : MvPolynomial (Fin 3) k →+* T) (hres : f (parameterResidual k) = 0)
    (hunit : IsUnit (f (MvPolynomial.X 0 * MvPolynomial.X 1))) :
    f (MvPolynomial.X 2) = 1 := by
  have residual : parameterResidual k =
      (MvPolynomial.X 0 * MvPolynomial.X 1) * (1 - MvPolynomial.X 2) := by
    unfold parameterResidual
    rw [mul_comm (MvPolynomial.X 1) (MvPolynomial.X 0)]
  rw [residual, map_mul, map_sub, map_one] at hres
  exact (sub_eq_zero.mp (hunit.mul_right_eq_zero.mp hres)).symm

/-- Example 8.15(3): the entire evaluated candidate ring, not just its points,
is the torus coordinate ring; rho becomes one. -/
theorem unit_candidate_ring_iso :
    ∃ e : UnitCandidateRing k ≃+* TorusRing k,
      (∀ c : k, e (algebraMap (CandidateRing k) (UnitCandidateRing k)
        (algebraMap k (CandidateRing k) c)) =
          algebraMap (MvPolynomial (Fin 2) k) (TorusRing k) (MvPolynomial.C c)) ∧
      e (algebraMap (CandidateRing k) (UnitCandidateRing k)
        (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
          algebraMap (MvPolynomial (Fin 2) k) (TorusRing k) (MvPolynomial.X 0) ∧
      e (algebraMap (CandidateRing k) (UnitCandidateRing k)
        (Ideal.Quotient.mk _ (MvPolynomial.X 1))) =
          algebraMap (MvPolynomial (Fin 2) k) (TorusRing k) (MvPolynomial.X 1) ∧
      e (algebraMap (CandidateRing k) (UnitCandidateRing k)
        (Ideal.Quotient.mk _ (MvPolynomial.X 2))) = 1 := by
  let P₂ := MvPolynomial (Fin 2) k
  let P₃ := MvPolynomial (Fin 3) k
  let q : P₃ →+* CandidateRing k := Ideal.Quotient.mk _
  let a₀ := algebraMap (CandidateRing k) (UnitCandidateRing k)
  let b₀ := algebraMap P₂ (TorusRing k)
  let x : P₂ := MvPolynomial.X 0
  let y : P₂ := MvPolynomial.X 1
  let δ : P₃ := MvPolynomial.X 0
  let μ : P₃ := MvPolynomial.X 1
  let ρ : P₃ := MvPolynomial.X 2
  let denA := q (δ * μ)
  let denB := x * y
  let coeffA : k →+* TorusRing k := b₀.comp MvPolynomial.C
  let coordsA : Fin 3 → TorusRing k := parameterCoordinates (b₀ x) (b₀ y) 1
  let evalA : P₃ →+* TorusRing k := MvPolynomial.eval₂Hom coeffA coordsA
  have evalA_X (i : Fin 3) : evalA (MvPolynomial.X i) = coordsA i :=
    MvPolynomial.eval₂Hom_X' coeffA coordsA i
  have evalA_zero : evalA (parameterResidual k) = 0 := by
    rw [parameterResidual, map_mul, map_mul, map_sub, map_one, evalA_X, evalA_X, evalA_X]
    change b₀ y * b₀ x * (1 - 1) = 0
    rw [sub_self, mul_zero]
  have evalA_ideal := vanish_span evalA (parameterResidual k) evalA_zero
  let baseA : CandidateRing k →+* TorusRing k := Ideal.Quotient.lift _ evalA evalA_ideal
  have baseA_apply (p : P₃) : baseA (q p) = evalA p :=
    Ideal.Quotient.lift_mk (Ideal.span {parameterResidual k}) evalA evalA_ideal
  have forwardC (c : k) : baseA (q (MvPolynomial.C c)) = b₀ (MvPolynomial.C c) :=
    (baseA_apply _).trans (MvPolynomial.eval₂Hom_C coeffA coordsA c)
  have forwardδ : baseA (q δ) = b₀ x := (baseA_apply δ).trans (evalA_X 0)
  have forwardμ : baseA (q μ) = b₀ y := (baseA_apply μ).trans (evalA_X 1)
  have forwardρ : baseA (q ρ) = 1 := (baseA_apply ρ).trans (evalA_X 2)
  let coeffB : k →+* UnitCandidateRing k := a₀.comp (q.comp MvPolynomial.C)
  let coordsB : Fin 2 → UnitCandidateRing k := Fin.cases (a₀ (q δ)) (fun _ => a₀ (q μ))
  let baseB : P₂ →+* UnitCandidateRing k := MvPolynomial.eval₂Hom coeffB coordsB
  have backwardC (c : k) : baseB (MvPolynomial.C c) = a₀ (q (MvPolynomial.C c)) :=
    MvPolynomial.eval₂Hom_C coeffB coordsB c
  have backwardδ : baseB x = a₀ (q δ) := MvPolynomial.eval₂Hom_X' coeffB coordsB 0
  have backwardμ : baseB y = a₀ (q μ) := MvPolynomial.eval₂Hom_X' coeffB coordsB 1
  have denA_unit : IsUnit (a₀ denA) := IsLocalization.Away.algebraMap_isUnit denA
  have denB_unit : IsUnit (b₀ denB) := IsLocalization.Away.algebraMap_isUnit denB
  have imageA : IsUnit (baseA denA) := by
    have h : baseA denA = b₀ denB := by simp [denA, denB, forwardδ, forwardμ]
    exact h.symm ▸ denB_unit
  have imageB : IsUnit (baseB denB) := by
    have h : baseB denB = a₀ denA := by simp [denA, denB, backwardδ, backwardμ]
    exact h.symm ▸ denA_unit
  let a : UnitCandidateRing k →+* TorusRing k := IsLocalization.Away.lift denA imageA
  let b : TorusRing k →+* UnitCandidateRing k := IsLocalization.Away.lift denB imageB
  have a_on (z : CandidateRing k) : a (a₀ z) = baseA z := IsLocalization.Away.lift_eq denA imageA z
  have b_on (z : P₂) : b (b₀ z) = baseB z := IsLocalization.Away.lift_eq denB imageB z
  have hres : (a₀.comp q) (parameterResidual k) = 0 := by
    change a₀ (q (parameterResidual k)) = 0
    exact (congrArg a₀ (residual_quotient_zero k)).trans (map_zero a₀)
  have rho_one : a₀ (q ρ) = 1 :=
    evaluated_rho_eq_one k (a₀.comp q) hres denA_unit
  have a_b : a.comp b = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers denB)
    apply MvPolynomial.ringHom_ext
    · intro c
      change a (b (b₀ (MvPolynomial.C c))) = b₀ (MvPolynomial.C c)
      rw [b_on, backwardC, a_on, forwardC]
    · intro j
      fin_cases j
      · change a (b (b₀ x)) = b₀ x
        rw [b_on, backwardδ, a_on, forwardδ]
      · change a (b (b₀ y)) = b₀ y
        rw [b_on, backwardμ, a_on, forwardμ]
  have b_a : b.comp a = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers denA)
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      change b (a (a₀ (q (MvPolynomial.C c)))) = a₀ (q (MvPolynomial.C c))
      rw [a_on, forwardC, b_on, backwardC]
    · intro j
      fin_cases j
      · change b (a (a₀ (q δ))) = a₀ (q δ)
        rw [a_on, forwardδ, b_on, backwardδ]
      · change b (a (a₀ (q μ))) = a₀ (q μ)
        rw [a_on, forwardμ, b_on, backwardμ]
      · change b (a (a₀ (q ρ))) = a₀ (q ρ)
        rw [a_on, forwardρ, map_one, rho_one]
  exact ⟨RingEquiv.ofRingHom a b a_b b_a, fun c => (a_on _).trans (forwardC c),
    (a_on _).trans forwardδ, (a_on _).trans forwardμ, (a_on _).trans forwardρ⟩

/-- Old busy-law coefficient ring, before any repair to the law is permitted. -/
abbrev OldCoefficientRing := MvPolynomial (Fin 2) k ⧸
  Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) * MvPolynomial.X 0}

/-- Invert both old coefficients while retaining the old busy law. -/
abbrev OldUnitRing := Localization.Away
  (Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X 1 : MvPolynomial (Fin 2) k) * MvPolynomial.X 0})
    (MvPolynomial.X 0 * MvPolynomial.X 1))

/-- Example 8.15(4): the old-law evaluated coordinate ring is the zero ring,
including when the base ring itself is the zero ring. -/
theorem old_unit_ring_subsingleton : Subsingleton (OldUnitRing k) := by
  let den : OldCoefficientRing k := Ideal.Quotient.mk _ (MvPolynomial.X 0 * MvPolynomial.X 1)
  have h : den = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [mul_comm]))
  have hu := IsLocalization.Away.algebraMap_isUnit (S := OldUnitRing k) den
  have hzero : IsUnit (0 : OldUnitRing k) := by simpa only [h, map_zero] using hu
  exact subsingleton_of_zero_eq_one (isUnit_zero_iff.mp hzero)

/-- Example 8.15(4): the solution scheme is empty over every base ring. -/
theorem old_unit_scheme_empty :
    IsEmpty (Scheme.Spec.obj (Opposite.op (CommRingCat.of (OldUnitRing k)))) := by
  letI := old_unit_ring_subsingleton k
  change IsEmpty (PrimeSpectrum (OldUnitRing k))
  infer_instance

/-- A nonzero test ring has no old-law point with both coefficients invertible.
For the zero test ring the scheme remains empty, but this point-set assertion changes. -/
theorem old_unit_no_nontrivial_points [Nontrivial R] (p : Parameters R)
    (hd : IsUnit p.delta) (hm : IsUnit p.mu) : ¬ Closed R (oldParameters R p.delta p.mu) := by
  intro h
  have hr := (closed_iff R _).mp h
  have hm0 : p.mu * p.delta = 0 := by simpa only [oldParameters, sub_zero, mul_one] using hr
  exact (hm.mul hd).ne_zero hm0

/-- The recovered busy carrier is exactly the full triple space, with inverse
keeping the original coordinates. -/
def repairedBusyEquiv (delta mu : R) : Busy R ⟨delta, mu, 1⟩ ≃ AmbientBusy R where
  toFun := Subtype.val
  invFun x := ⟨x, repaired_law R delta mu x⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Named-coordinate comparisons of candidates are discrete: all names are fixed. -/
abbrev CandidateGroupoid := Discrete (Candidate R)

/-- Candidate reconstruction retains every comparison, as well as every object. -/
theorem candidate_groupoid_recovery [Algebra k R] :
    Nonempty (Discrete (CandidateRing k →ₐ[k] R) ≌ CandidateGroupoid R) := by
  exact ⟨Discrete.equivalence (candidatePointEquivalence R k)⟩

/-- Ring maps send the actual closure/word condition to the same condition. -/
theorem candidate_map_condition {S : Type u} [CommRing S] (f : R →+* S)
    (p : Candidate R) :
    Closed S (Parameters.map R f p.val) ∧ AllWordsPreserved S (Parameters.map R f p.val) := by
  apply (closed_all_words_iff S _).mpr
  simpa only [Parameters.map, map_mul, map_sub, map_one, map_zero] using
    congrArg f ((closed_all_words_iff R p.val).mp p.property)

/-- The actual coefficient-change map on candidates, including their named parameters. -/
def Candidate.map {S : Type u} [CommRing S] (f : R →+* S) (p : Candidate R) : Candidate S :=
  ⟨Parameters.map R f p.val, candidate_map_condition R f p⟩

/-- Example 8.15(2–3): point reconstruction is natural for every algebra map.
The same equivalence recovers all coordinates at every coefficient algebra. -/
theorem candidate_points_natural :
    ∃ e : ∀ (S : Type u) [CommRing S] [Algebra k S],
      (CandidateRing k →ₐ[k] S) ≃ Candidate S,
      ∀ (S T : Type u) [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
        (f : S →ₐ[k] T) (q : CandidateRing k →ₐ[k] S),
        e T (f.comp q) = Candidate.map S f.toRingHom (e S q) := by
  exact ⟨fun S _ _ => candidatePointEquivalence S k, fun _ _ _ _ _ _ _ _ => Subtype.ext rfl⟩

/-- The closure predicate is inhabited for rho one over every coefficient ring. -/
theorem closed_repaired (delta mu : R) : Closed R ⟨delta, mu, 1⟩ := by
  rw [closed_iff]
  simp

/-- The closure predicate is not tautological, even for rational parameters. -/
theorem rational_old_not_closed : ¬ Closed ℚ (oldParameters ℚ 1 1) := by
  rw [closed_iff]
  norm_num [oldParameters]

/-- Example 8.15's unnamed comparison: at mu zero, the finish formula
cannot recover the named parameter rho. This motivates retaining the name. -/
theorem mu_zero_finish_independent (delta rho rho' : R) (x : AmbientBusy R) :
    finish R ⟨delta, 0, rho⟩ x = finish R ⟨delta, 0, rho'⟩ x := by
  simp [finish]

/-- Distinct named parameters can therefore give the same formula when names
are forgotten, even though they remain distinct candidates. -/
theorem named_parameters_distinct [Nontrivial R] (delta : R) :
    (⟨delta, 0, 0⟩ : Parameters R) ≠ ⟨delta, 0, 1⟩ := by
  intro h
  have he := congrArg Parameters.rho h
  exact zero_ne_one he

/-- The all-word semantic condition has a negative witness independently
of its algebraic characterization. -/
theorem rational_old_words_fail : ¬ AllWordsPreserved ℚ (oldParameters ℚ 1 1) := by
  intro preserves
  let p := oldParameters ℚ 1 1
  let x : Busy ℚ p := ⟨(0, 0, 0), by norm_num [p, law, oldParameters]⟩
  let w : @Quiver.Path (Phase ℚ) (phaseQuiver ℚ) Phase.busy Phase.busy :=
    .cons .nil (Operation.applyBusy (1 : ℚ))
  have dom := (preserves w x).1
  have law_after : law ℚ p (applyBusy ℚ p 1 x.val) = 0 := dom.2.1
  norm_num [x, p, law, applyBusy, oldParameters] at law_after

end SHIGURE.ConstrainedChanges.PhaseLedger


namespace SHIGURE.ConstrainedChanges.NaturalityWitness

open CategoryTheory SHIGURE.SemanticChanges

/-- A single state sort for the positive/negative generator-naturality witnesses. -/
inductive PhaseSort where
  | state

/-- Generator for the naturality test of Proposition 8.18. A single loop on the constant integer
carrier tests which increments commute with the change of index. -/
instance sortQuiver : Quiver PhaseSort where
  Hom _ _ := PUnit

/-- A constant state family whose generator changes with the coefficient vertex;
the transition 0→1 exposes failure of primitive naturality. -/
def varyingGenerator : PartialSystemFamily (Fin 2) PhaseSort where
  State _ := (Functor.const (Fin 2)).obj ℤ
  step _ b x := Part.some ((show ℤ from x) + (b.val : ℤ))

/-- The same carrier with a coefficient-independent generator is natural. -/
def constantGenerator : PartialSystemFamily (Fin 2) PhaseSort where
  State _ := (Functor.const (Fin 2)).obj ℤ
  step _ _ x := Part.some ((show ℤ from x) + (1 : ℤ))

/-- Positive instance for the generator-level naturality predicate. -/
theorem constantGenerator_natural : constantGenerator.NaturalSteps := by
  intro b c f s t e x hx
  exact ⟨True.intro, rfl⟩

/-- Negative instance for generator naturality: 0 and 1 produce different values. -/
theorem varyingGenerator_not_natural : ¬ varyingGenerator.NaturalSteps := by
  intro natural
  let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  obtain ⟨_, equation⟩ := natural f (s := .state) (t := .state) PUnit.unit (0 : ℤ) True.intro
  change (0 : ℤ) + 0 = 0 + 1 at equation
  norm_num at equation

end SHIGURE.ConstrainedChanges.NaturalityWitness


namespace SHIGURE.ConstrainedChanges.PathLengthExample

noncomputable section

open CategoryTheory SHIGURE.SemanticChanges

/-- A concrete one-object semantic category, with one witnessed identity change. -/
abbrev Model := Discrete PUnit

/-- The rule retains an actual evaluated semantic arrow. -/
def oneStep : Discrete PUnit ⥤ ChangeGroupoid Model :=
  (Functor.const (Discrete PUnit)).obj (change Model (𝟙 (Discrete.mk PUnit.unit)))

/-- A genuine length-one path, with its edge witness and both endpoint identifications. -/
def first : GeneralChangePath oneStep 1 where
  vertex _ := ⟨Discrete.mk PUnit.unit⟩
  edge _ := Discrete.mk PUnit.unit
  sourceIso _ := Iso.refl _
  targetIso _ := Iso.refl _

/-- A second actual one-step path, retained separately in the concatenation. -/
def second : GeneralChangePath oneStep 1 := first

/-- Actual concatenation uses the specified identification of its two middle models. -/
def concatenated : GeneralPathJoin oneStep 1 1 :=
  generalConcat oneStep first second (Iso.refl _)

/-- The length evaluation reads the actual number of edge witnesses. -/
def length {n : ℕ} (_ : GeneralChangePath oneStep n) : ℕ := n

/-- On actual concatenation the same evaluation adds both lists of edge witnesses. -/
def joinedLength {n m : ℕ} (_ : GeneralPathJoin oneStep n m) : ℕ := n + m

/-- The discrete evaluation functor reads length on every actual path and comparison. -/
def lengthEvaluation (n : ℕ) : GeneralChangePath oneStep n ⥤ Discrete ℕ :=
  (Functor.const (GeneralChangePath oneStep n)).obj (Discrete.mk n)

/-- The same discrete evaluation on actual concatenations counts both edge lists. -/
def joinedLengthEvaluation (n m : ℕ) : GeneralPathJoin oneStep n m ⥤ Discrete ℕ :=
  (Functor.const (GeneralPathJoin oneStep n m)).obj (Discrete.mk (n + m))

/-- The independently selected one-stage evaluation condition. -/
def OneStage (value : ℕ) : Prop := value = 1

/-- The unnamed example in §8.4 uses two actual length-one paths: each satisfies
the one-stage condition, and their actual concatenation has length two and fails it. -/
theorem one_stage_not_preserved_by_concatenation :
    OneStage (length first) ∧ OneStage (length second) ∧
      joinedLength concatenated = 2 ∧ ¬ OneStage (joinedLength concatenated) := by
  norm_num [OneStage, length, joinedLength]

/-- The one-stage allowed subset is accepted by both discrete evaluation
functors before concatenation and rejected by the actual joined evaluation. -/
theorem one_stage_discrete_evaluation_fails_after_concat :
    ((lengthEvaluation 1).obj first).as ∈ ({1} : Set ℕ) ∧
      ((lengthEvaluation 1).obj second).as ∈ ({1} : Set ℕ) ∧
      ((joinedLengthEvaluation 1 1).obj concatenated).as = 2 ∧
      ((joinedLengthEvaluation 1 1).obj concatenated).as ∉ ({1} : Set ℕ) := by
  decide

universe i j i' j'

/-- A fixed path in the singleton example, available at any length and object universes. -/
private def discreteUnitPath
    (F : Discrete (PUnit : Type i) ⥤ ChangeGroupoid (Discrete (PUnit : Type j)))
    (n : ℕ) : GeneralChangePath F n where
  vertex _ := ⟨Discrete.mk PUnit.unit⟩
  edge _ := Discrete.mk PUnit.unit
  sourceIso _ := eqToIso (Subsingleton.elim _ _)
  targetIso _ := eqToIso (Subsingleton.elim _ _)

/-- The singleton model and witness categories determine a comparison of any two paths. -/
private def discreteUnitPathHom
    (F : Discrete (PUnit : Type i) ⥤ ChangeGroupoid (Discrete (PUnit : Type j)))
    {n : ℕ} (p q : GeneralChangePath F n) : p ⟶ q where
  vertex _ := ⟨eqToIso (Subsingleton.elim _ _)⟩
  edge _ := eqToHom (Subsingleton.elim _ _)
  source_comm _ := Subsingleton.elim _ _
  target_comm _ := Subsingleton.elim _ _

/-- On the singleton example the vertex and rule components of a path comparison are unique. -/
private theorem discreteUnitPathHom_subsingleton
    (F : Discrete (PUnit : Type i) ⥤ ChangeGroupoid (Discrete (PUnit : Type j)))
    {n : ℕ} (p q : GeneralChangePath F n) : Subsingleton (p ⟶ q) := by
  constructor
  intro f g
  apply GeneralChangePathHom.ext
  · funext z
    apply Core.hom_ext
    exact Subsingleton.elim _ _
  · funext z
    exact Subsingleton.elim _ _

/-- Singleton path categories of the same length may use independent model and witness universes. -/
private noncomputable def discreteUnitPathEquivalence
    (F : Discrete (PUnit : Type i) ⥤ ChangeGroupoid (Discrete (PUnit : Type j)))
    (G : Discrete (PUnit : Type i') ⥤ ChangeGroupoid (Discrete (PUnit : Type j')))
    (n : ℕ) : GeneralChangePath F n ≌ GeneralChangePath G n := by
  let p := discreteUnitPath F n
  let q := discreteUnitPath G n
  let H : GeneralChangePath F n ⥤ GeneralChangePath G n := (Functor.const _).obj q
  letI : H.Full := ⟨fun {x y} f =>
    ⟨discreteUnitPathHom F x y, (discreteUnitPathHom_subsingleton G q q).elim (H.map _) f⟩⟩
  letI : H.Faithful := ⟨fun {x y} {f g} _ => (discreteUnitPathHom_subsingleton F x y).elim f g⟩
  letI : H.EssSurj := ⟨fun y => ⟨p, ⟨asIso (discreteUnitPathHom G q y)⟩⟩⟩
  letI : H.IsEquivalence := {}
  exact H.asEquivalence

/-- Standard path concatenation followed by the equivalence of singleton path universes. -/
private noncomputable def discreteUnitJoinEquivalence
    (F : Discrete (PUnit : Type i) ⥤ ChangeGroupoid (Discrete (PUnit : Type j)))
    (G : Discrete (PUnit : Type i') ⥤ ChangeGroupoid (Discrete (PUnit : Type j')))
    (n m : ℕ) : GeneralPathJoin F n m ≌ GeneralChangePath G (n + m) :=
  (Classical.choose (generalPath_concat_equivalence F n m)).trans
    (discreteUnitPathEquivalence F G (n + m))

/-- Normalizing the actual concatenation recovers a length-two path, so the
failure persists in the standard finite-indexed length-addition presentation. -/
theorem normalized_concatenation_not_one_stage :
    ∃ q : GeneralPathJoin oneStep 1 1 ≌ GeneralChangePath oneStep 2,
      length (q.functor.obj concatenated) = 2 ∧ ¬ OneStage (length (q.functor.obj concatenated)) := by
  exact ⟨discreteUnitJoinEquivalence oneStep oneStep 1 1, by norm_num [length, OneStage]⟩

end

end SHIGURE.ConstrainedChanges.PathLengthExample


namespace SHIGURE.ConstrainedChanges.TransportDomainExamples

universe v

open CategoryTheory CategoryTheory.Functor

noncomputable section

/-- The review counterexample is an actual commuting triangle, with Bool
mapping to one old/new state. It belongs only to the ambient helper. -/
def collapsed : TransportTriangle (Type) where
  domain := Bool
  old := PUnit
  new := PUnit
  inclusion _ := PUnit.unit
  semantic := id
  transport := ⟨fun _ => PUnit.unit, rfl⟩

/-- The two-to-one triangle is excluded from the main subset-domain family. -/
theorem collapsed_not_subobject : ¬ collapsed.IsSubobject := by
  intro h
  exact Bool.false_ne_true ((mono_iff_injective collapsed.inclusion).mp h (show
    collapsed.inclusion false = collapsed.inclusion true from rfl))

/-- No invertible three-component comparison can turn the collapsed domain
into a genuine state subset. -/
theorem collapsed_not_isomorphic_subset (x : SubsetTransportTriangle (Type)) :
    ¬ Nonempty (collapsed ≅ x.obj) := by
  intro comparison
  obtain ⟨b, a, _, _, inclusion, _⟩ := (transport_comparison_iso_iff _ _).mp comparison
  have hx := (mono_iff_injective x.obj.inclusion).mp x.property
  have hb := (mono_iff_injective b.hom).mp inferInstance
  have h₀ := ConcreteCategory.congr_hom inclusion false
  have h₁ := ConcreteCategory.congr_hom inclusion true
  exact Bool.false_ne_true (hb (hx (h₀.trans h₁.symm)))

/-- Example for Construction 8.17. Over the identity of a singleton, the unique maps out of the
empty domain satisfy equation (8.3). -/
def emptyDomain : TransportTriangle (Type) where
  domain := Empty
  old := PUnit
  new := PUnit
  inclusion := Empty.elim
  semantic := id
  transport := ⟨Empty.elim, rfl⟩

/-- Empty domains satisfy the actual monic-domain requirement. -/
theorem emptyDomain_subobject : emptyDomain.IsSubobject := by
  apply (mono_iff_injective emptyDomain.inclusion).mpr
  intro x y h
  exact x.elim

/-- The identity inclusion remains a legitimate state transport. -/
def identityDomain : TransportTriangle (Type) where
  domain := Bool
  old := Bool
  new := Bool
  inclusion := id
  semantic := id
  transport := ⟨id, rfl⟩

/-- Identity domains satisfy the actual monic-domain requirement. -/
theorem identityDomain_subobject : identityDomain.IsSubobject := by
  change Mono (𝟙 Bool)
  infer_instance

/-- A proper singleton subset of two old states also remains permitted. -/
def properDomain : TransportTriangle (Type) where
  domain := PUnit
  old := Bool
  new := Bool
  inclusion _ := false
  semantic := id
  transport := ⟨fun _ => false, rfl⟩

/-- Domain check for Construction 8.17. The singleton gives injectivity of the map picking false,
even though true lies outside its image. -/
theorem properDomain_subobject : properDomain.IsSubobject := by
  apply (mono_iff_injective properDomain.inclusion).mpr
  change Function.Injective (fun _ : PUnit => false)
  exact fun {_ _} _ => Subsingleton.elim _ _

/-- The main family does not accidentally require surjectivity of its domain inclusion. -/
theorem properDomain_not_surjective : ¬ Function.Surjective properDomain.inclusion := by
  intro surjective
  obtain ⟨_, h⟩ := surjective true
  exact Bool.false_ne_true h

/-- Actual accepted objects, retaining their original inclusions and lift maps. -/
def emptyAccepted : StateTransportGroupoid (Type) := ⟨⟨emptyDomain, emptyDomain_subobject⟩⟩

/-- Object for Construction 8.17. Identity inclusion and lift give a transport defined on both
Boolean states. -/
def identityAccepted : StateTransportGroupoid (Type) := ⟨⟨identityDomain, identityDomain_subobject⟩⟩

/-- Object for Construction 8.17. The monic singleton inclusion admits a transport defined only at
false over the same Boolean identity map. -/
def properAccepted : StateTransportGroupoid (Type) := ⟨⟨properDomain, properDomain_subobject⟩⟩

variable (B : Type u) [Category.{v} B]

/-- Any actual coefficient object detects that the constant Bool-to-one map
is not a subfunctor. An empty indexing category is intentionally not assumed nonempty. -/
theorem constantCollapsed_not_subobject (b : B) :
    ¬ (constantTriangle B collapsed).IsSubobject := by
  intro mono
  have injective := (state_subfunctor_iff_injective _).mp mono b
  exact Bool.false_ne_true (injective (a₁ := false) (a₂ := true) rfl)

/-- In the real algebra indexing category the identity S-algebra supplies the
coefficient object, so the bad two-to-one example is always excluded. -/
theorem algebraCollapsed_not_subobject (k : Type) [CommRing k] (S : CommAlgCat.{0} k) :
    ¬ (constantTriangle (Under S) collapsed).IsSubobject := by
  exact constantCollapsed_not_subobject (Under S) (Under.mk (𝟙 S))

end

end SHIGURE.ConstrainedChanges.TransportDomainExamples
