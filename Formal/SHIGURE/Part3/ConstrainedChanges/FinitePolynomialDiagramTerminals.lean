import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramRuleTransport
import Formal.SHIGURE.Part3.SemanticChanges.CompletionCandidates.LedgerWordConnection
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalPolynomialContextFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationContextExamples
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback
import Formal.SHIGURE.Part3.SemanticChanges.TotalComparisonArrowIsomorphisms

/-! # Actual ledger and supported-translation consumers of whole Hpoly

The ledger consumer assembles the original split and atomic module models,
their p/i/j data and their original preservation equations into one typed
finite record. Existing six-coefficient, fixed-projection-ring and all-word
results are reused. Shared parameter and observed-value carriers remain fixed.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.LedgerWholeComparisons

open CategoryTheory MvPolynomial PolynomialRealizations
  PolynomialNaturalMaps SemanticChanges SemanticChanges.CompletionCandidates

/-- Original split state, original single-ledger state and the two fixed roles. -/
inductive LedgerSort : Type u
  | split | single | parameter | value
  deriving DecidableEq

/-- The original two split updates, atomic update and actual state readout. -/
inductive LedgerOperation : Type u
  | splitApply | splitCompact | singleApply | project
  deriving DecidableEq

/-- Both original read quantities keep their common observed-value carrier. -/
inductive LedgerQuantity : Type u
  | splitRead | singleRead
  deriving DecidableEq

/-- The original module vocabulary is assembled without forgetting either
endpoint or the p state map between them. -/
def ledgerSignature : Signature.{u} where
  SortType := LedgerSort
  Total := LedgerOperation
  Rel := PEmpty
  Partial := PEmpty
  Quantity := LedgerQuantity
  totalArity
    | .splitApply | .splitCompact => ⟨[.split, .parameter], .split⟩
    | .singleApply => ⟨[.single, .parameter], .single⟩
    | .project => ⟨[.split], .single⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity
    | .splitRead => ⟨[.split], .value⟩
    | .singleRead => ⟨[.single], .value⟩

/-- These are the two actual module ranks and the original scalar fixed carriers. -/
def ledgerRank : LedgerSort.{u} → ℕ
  | .split => 2
  | .single | .parameter | .value => 1

/-- 台帳署名には関係記号がない。 -/
instance : IsEmpty ledgerSignature.Rel := inferInstanceAs (IsEmpty PEmpty)
/-- 台帳署名には部分写像記号がない。 -/
instance : IsEmpty ledgerSignature.Partial := inferInstanceAs (IsEmpty PEmpty)

variable {R : Type u} [CommRing R]

/-- Original parameterized split update as a natural linear primitive on
its full state/parameter input coordinates. -/
private def splitUpdateLinear
    (direction : NaturalLinearMap R (ULift.{u} (Fin 1)) (ULift.{u} (Fin 2))) :
    NaturalLinearMap R
      (InputCoordinate (sig := ledgerSignature) ledgerRank [.split, .parameter])
        (ULift.{u} (Fin 2)) where
  app U _ _ :=
    (LinearMap.pi (fun j : ULift.{u} (Fin 2) =>
      LinearMap.proj (R := U) (φ := fun _ => U) (⟨⟨LedgerSort.split, .here⟩, j.down⟩ :
        InputCoordinate (sig := ledgerSignature) ledgerRank [.split, .parameter]))) +
    (direction.app U).comp (LinearMap.pi (fun _ : ULift.{u} (Fin 1) =>
      LinearMap.proj (R := U) (φ := fun _ => U) (⟨⟨LedgerSort.parameter, .there .here⟩, (0 : Fin 1)⟩ :
        InputCoordinate (sig := ledgerSignature) ledgerRank [.split, .parameter])))
  naturality f x j := by
    change f (x ⟨⟨LedgerSort.split, .here⟩, j.down⟩ +
      direction.app _ (fun _ => x ⟨⟨LedgerSort.parameter, .there .here⟩, (0 : Fin 1)⟩) j) =
      f (x ⟨⟨LedgerSort.split, .here⟩, j.down⟩) +
        direction.app _ (fun _ => f (x ⟨⟨LedgerSort.parameter, .there .here⟩, (0 : Fin 1)⟩)) j
    rw [map_add, direction.naturality]
    rfl

/-- Original p on the typed split-state input, retaining its whole natural family. -/
private def splitReadLinear
    (p : NaturalLinearMap R (ULift.{u} (Fin 2)) (ULift.{u} (Fin 1))) :
    NaturalLinearMap R (InputCoordinate (sig := ledgerSignature) ledgerRank [.split])
      (ULift.{u} (Fin 1)) where
  app U _ _ := (p.app U).comp (LinearMap.pi (fun j : ULift.{u} (Fin 2) =>
    LinearMap.proj (R := U) (φ := fun _ => U) (⟨⟨LedgerSort.split, .here⟩, j.down⟩ :
      InputCoordinate (sig := ledgerSignature) ledgerRank [.split])))
  naturality f x j := p.naturality f (fun k => x ⟨⟨LedgerSort.split, .here⟩, k.down⟩) j

/-- The original atomic primitive is state plus its fixed external parameter. -/
private def singleUpdateLinear :
    NaturalLinearMap R
      (InputCoordinate (sig := ledgerSignature) ledgerRank [.single, .parameter])
        (ULift.{u} (Fin 1)) where
  app U _ _ :=
    (LinearMap.pi (fun _ : ULift.{u} (Fin 1) =>
      LinearMap.proj (R := U) (φ := fun _ => U) (⟨⟨LedgerSort.single, .here⟩, (0 : Fin 1)⟩ :
        InputCoordinate (sig := ledgerSignature) ledgerRank [.single, .parameter]))) +
    (LinearMap.pi (fun _ : ULift.{u} (Fin 1) =>
      LinearMap.proj (R := U) (φ := fun _ => U) (⟨⟨LedgerSort.parameter, .there .here⟩, (0 : Fin 1)⟩ :
        InputCoordinate (sig := ledgerSignature) ledgerRank [.single, .parameter])))
  naturality f x j := by
    change f (x ⟨⟨LedgerSort.single, .here⟩, (0 : Fin 1)⟩ +
      x ⟨⟨LedgerSort.parameter, .there .here⟩, (0 : Fin 1)⟩) = _
    exact map_add f _ _

/-- The original atomic observation is the scalar state itself. -/
private def singleReadLinear :
    NaturalLinearMap R (InputCoordinate (sig := ledgerSignature) ledgerRank [.single])
      (ULift.{u} (Fin 1)) where
  app U _ _ := LinearMap.pi (fun _ : ULift.{u} (Fin 1) =>
    LinearMap.proj (R := U) (φ := fun _ => U) (⟨⟨LedgerSort.single, .here⟩, (0 : Fin 1)⟩ :
      InputCoordinate (sig := ledgerSignature) ledgerRank [.single]))
  naturality _ _ _ := rfl

/-- Every original total primitive is read directly from the independent p/i/j data. -/
def ledgerTotalLinear (D : LedgerRawData R) : (op : ledgerSignature.Total) →
    NaturalLinearMap R (InputCoordinate (sig := ledgerSignature) ledgerRank (ledgerSignature.totalArity op).inputs)
      (ULift.{u} (Fin (ledgerRank (ledgerSignature.totalArity op).output)))
  | .splitApply => splitUpdateLinear D.i
  | .splitCompact => splitUpdateLinear D.j
  | .singleApply => singleUpdateLinear
  | .project => splitReadLinear D.p

/-- Both actual observations retain their original separate output sort. -/
def ledgerQuantityLinear (D : LedgerRawData R) : (q : ledgerSignature.Quantity) →
    NaturalLinearMap R (InputCoordinate (sig := ledgerSignature) ledgerRank (ledgerSignature.quantityArity q).inputs)
      (ULift.{u} (Fin (ledgerRank (ledgerSignature.quantityArity q).output)))
  | .splitRead => splitReadLinear D.p
  | .singleRead => singleReadLinear

/-- Independent original ledger data defines the actual all-algebra
polynomial structure before any preservation equations are imposed. -/
def ledgerNaturalStructure (D : LedgerRawData R) :
    NaturalStructure R ledgerSignature ledgerRank where
  total op := (ledgerTotalLinear D op).toNaturalMap
  quantity q := (ledgerQuantityLinear D q).toNaturalMap

/-- Every natural linear primitive has the full original degree-one bound,
including over a zero ring. -/
private theorem linear_primitive_degree {I K : Type u} [Finite I]
    (F : NaturalLinearMap R I K) (i : K) : (extract F.toNaturalMap i).totalDegree ≤ 1 := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  rw [extract_toNaturalMap]
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  rcases subsingleton_or_nontrivial R with h | h
  · letI := h
    rw [Subsingleton.elim (X j : MvPolynomial I R) 0, totalDegree_zero]
    exact Nat.zero_le _
  · letI := h
    exact (totalDegree_X j).le

/-- Original source/target primitives are linear, hence fit their prescribed degree chart. -/
def ledgerDegree : PrimitiveDegreeBounds ledgerSignature where
  total _ := 1
  quantity _ := 1

/-- Full generic coefficient extraction retains every actual primitive within degree one. -/
theorem ledgerNaturalStructure_bounds (D : LedgerRawData R) :
    (ledgerNaturalStructure D).HasDegreeBounds ledgerDegree := by
  constructor
  · intro op j
    rw [mem_restrictTotalDegree]
    exact linear_primitive_degree (ledgerTotalLinear D op) ⟨j⟩
  · intro q j
    rw [mem_restrictTotalDegree]
    exact linear_primitive_degree (ledgerQuantityLinear D q) ⟨j⟩

/-- The original state map p applied to an actual split-state term. -/
def projectTerm {Γ : List LedgerSort.{u}} (t : Term ledgerSignature Γ .split) :
    Term ledgerSignature Γ .single := .app (.total (show ledgerSignature.Total from LedgerOperation.project)) (.argsCons t .argsNil)

/-- The two original arguments retain their actual typed source context. -/
private def ledgerInputTerms : ∀ {s : LedgerSort.{u}},
    Var [.split, .parameter] s → Term ledgerSignature [.split, .parameter] s :=
  fun i => .var i

/-- Both preservation equations retain the actual state/parameter context. -/
def ledgerEquation : SemanticChanges.CopyingLedgerExamples.OperationName.{u} →
    ActualPolynomialEquation ledgerSignature
  | .apply => ⟨[.split, .parameter], .single,
      projectTerm (.app (.total (show ledgerSignature.Total from LedgerOperation.splitApply)) ledgerInputTerms),
      .app (.total (show ledgerSignature.Total from LedgerOperation.singleApply))
        (.argsCons (projectTerm (.var .here)) (.argsCons (.var (.there .here)) .argsNil))⟩
  | .compact => ⟨[.split, .parameter], .single,
      projectTerm (.app (.total (show ledgerSignature.Total from LedgerOperation.splitCompact)) ledgerInputTerms),
      projectTerm (.var .here)⟩

/-- The typed apply equation is the original native ledger read/update square. -/
private theorem apply_equation_iff (D : LedgerRawData R)
    (U : Type u) [CommRing U] [Algebra R U] :
    (ledgerEquation .apply).toLaw.Holds ((ledgerNaturalStructure D).toStructure U) ↔
      ∀ (v : Fin 2 → U) (a : U),
        D.read U (D.step U .apply v a) = D.read U v + a := by
  rw [ActualPolynomialEquation.holds_iff_totalValue]
  constructor
  · intro h v a
    have point := congrFun (h (Assignment.cons v
      (Assignment.cons (fun _ => a) Assignment.empty))) (0 : Fin 1)
    exact point
  · intro h xs
    funext j
    change Fin 1 at j
    have j0 : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact h (xs .here) (xs (.there .here) (0 : Fin 1))

/-- Compaction is translated to the original empty word, not to atomic apply. -/
private theorem compact_equation_iff (D : LedgerRawData R)
    (U : Type u) [CommRing U] [Algebra R U] :
    (ledgerEquation .compact).toLaw.Holds ((ledgerNaturalStructure D).toStructure U) ↔
      ∀ (v : Fin 2 → U) (a : U),
        D.read U (D.step U .compact v a) = D.read U v := by
  rw [ActualPolynomialEquation.holds_iff_totalValue]
  constructor
  · intro h v a
    have point := congrFun (h (Assignment.cons v
      (Assignment.cons (fun _ => a) Assignment.empty))) (0 : Fin 1)
    exact point
  · intro h xs
    funext j
    change Fin 1 at j
    have j0 : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    exact h (xs .here) (xs (.there .here) (0 : Fin 1))

/-- Original natural linear readout sends the zero state to zero. -/
private theorem ledger_read_zero (D : LedgerRawData R)
    (U : Type u) [CommRing U] [Algebra R U] : D.read U (0 : Fin 2 → U) = 0 :=
  congrFun (map_zero (D.p.app U)) (⟨0⟩ : ULift.{u} (Fin 1))

/-- The actual typed whole-model Laws are precisely the independently
specified original all-algebra ledger conditions, with no coefficient surrogate. -/
theorem ledger_laws_iff_admissible (D : LedgerRawData R) :
    (∀ (U : Type u) [CommRing U] [Algebra R U],
      (equationTheory ledgerEquation).Holds ((ledgerNaturalStructure D).toStructure U)) ↔
        D.Admissible := by
  constructor
  · intro h U inst alg
    constructor
    · intro a
      have point := (apply_equation_iff D U).1 (h U .apply) 0 a
      change D.read U ((0 : Fin 2 → U) + fun k => D.i.app U (fun _ => a) ⟨k⟩) =
        D.read U 0 + a at point
      simpa only [zero_add, ledger_read_zero] using point
    · intro a
      have point := (compact_equation_iff D U).1 (h U .compact) 0 a
      change D.read U ((0 : Fin 2 → U) + fun k => D.j.app U (fun _ => a) ⟨k⟩) =
        D.read U 0 at point
      simpa only [zero_add, ledger_read_zero] using point
  · intro h U inst alg op
    cases op with
    | apply =>
      apply (apply_equation_iff D U).2
      intro v a
      change D.p.app U ((fun k => v k.down) + D.i.app U (fun _ => a)) ⟨0⟩ =
        D.p.app U (fun k => v k.down) ⟨0⟩ + a
      rw [map_add, Pi.add_apply]
      exact congrArg (D.read U v + ·) ((h U).1 a)
    | compact =>
      apply (compact_equation_iff D U).2
      intro v a
      change D.p.app U ((fun k => v k.down) + D.j.app U (fun _ => a)) ⟨0⟩ =
        D.p.app U (fun k => v k.down) ⟨0⟩
      rw [map_add, Pi.add_apply]
      simpa only [add_zero] using congrArg (D.read U v + ·) ((h U).2 a)

/-- The combined typed Laws are exactly preservation in the original
module source/atomic target models, with their original actual translation. -/
theorem ledger_laws_iff_original_native_preserves (D : LedgerRawData R) :
    (∀ (U : Type u) [CommRing U] [Algebra R U],
      (equationTheory ledgerEquation).Holds ((ledgerNaturalStructure D).toStructure U)) ↔
      ∀ (U : Type u) [CommRing U] [Algebra R U],
        PrimitivePreserves SemanticChanges.CopyingLedgerExamples.interpretation
          (D.sourceModel U) (SemanticChanges.CopyingLedgerExamples.atomicModel U)
            (D.nativeMaps U) :=
  (ledger_laws_iff_admissible D).trans D.admissible_iff_native_preserves

/-- All independently supplied admissible original ledger data defines the
actual lawful polynomial model used by the whole finite-diagram consumer. -/
def ledgerNaturalModel (D : LedgerLinearData R) :
    NaturalModel R (equationTheory ledgerEquation) ledgerRank :=
  ⟨ledgerNaturalStructure D.val, (ledger_laws_iff_admissible D.val).2 D.property⟩

/-- The independently supplied bad integer data fails the very same actual
whole-model Law, reusing the original native ledger counterexample. -/
theorem bad_integer_not_lawful :
    ¬ (∀ (U : Type) [CommRing U] [Algebra ℤ U],
      (equationTheory ledgerEquation).Holds
        ((ledgerNaturalStructure (ledgerRawOfCoefficients ledgerBadIntegerCoefficients)).toStructure U)) := by
  intro holds
  exact ledgerBadInteger_not_admissible
    ((ledger_laws_iff_admissible (ledgerRawOfCoefficients ledgerBadIntegerCoefficients)).1 holds)

/-- Every original operation name is one of four concrete finite positions. -/
instance ledgerOperationFinite : Finite LedgerOperation.{u} := by
  let index : LedgerOperation.{u} → Fin 4
    | .splitApply => 0 | .splitCompact => 1 | .singleApply => 2 | .project => 3
  exact Finite.of_injective index (by
    intro a b h
    cases a <;> cases b <;> first | rfl | simp [index] at h)

/-- The two original read quantities have their own independent finite positions. -/
instance ledgerQuantityFinite : Finite LedgerQuantity.{u} := by
  let index : LedgerQuantity.{u} → Fin 2 | .splitRead => 0 | .singleRead => 1
  exact Finite.of_injective index (by
    intro a b h
    cases a <;> cases b <;> first | rfl | simp [index] at h)

/-- Expose the original finite operation type through its signature projection. -/
instance : Finite ledgerSignature.Total := ledgerOperationFinite

/-- Expose the original finite observation type through its signature projection. -/
instance : Finite ledgerSignature.Quantity := ledgerQuantityFinite

/-- Actual arithmetic generation of every six-coefficient ledger model uses
all original primitive polynomials, followed by the original degree/Law assembly. -/
def ledgerQuotedModel (D : LedgerLinearData R) :=
  primitiveRecordQuoteModel (sig := ledgerSignature) (rank := ledgerRank) (R := R)
    ledgerDegree ledgerEquation (ledgerNaturalModel D) (ledgerNaturalStructure_bounds D.val)

/-- Whole arithmetic evaluation recovers the original independently supplied
ledger model, including both updates, both observations and the p state map. -/
theorem ledgerQuotedModel_recovers (D : LedgerLinearData R) :
    primitiveRecordEvaluateModel (sig := ledgerSignature) (rank := ledgerRank) (R := R)
      ledgerDegree ledgerEquation (ledgerQuotedModel D) = ledgerNaturalModel D :=
  primitiveRecordEvaluateModel_quoteModel ledgerDegree ledgerEquation
    (ledgerNaturalModel D) (ledgerNaturalStructure_bounds D.val)

/-- The fixed-projection lambda/mu family is an actual positive instance;
its full arithmetic record has the original whole-model normal form. -/
theorem ledgerSplit_model_recovers (lam mu : R) :
    primitiveRecordEvaluateModel (sig := ledgerSignature) (rank := ledgerRank) (R := R)
      ledgerDegree ledgerEquation (ledgerQuotedModel (ledgerSplitData lam mu)) =
        ledgerNaturalModel (ledgerSplitData lam mu) := ledgerQuotedModel_recovers _

/-- The polynomial p primitive is the original native ledger arrow on
its actual state carrier, on every coefficient algebra. -/
theorem ledger_project_nativeArrow (D : LedgerLinearData R)
    (U : Type u) [CommRing U] [Algebra R U] (v : Fin 2 → U) :
    ((ledgerNaturalModel D).evaluate U).obj.total .project
      (Assignment.cons v Assignment.empty) (0 : Fin 1) =
        (D.nativeArrow U).hom.onSort
          SemanticChanges.CopyingProjectionExamples.SortName.state v := rfl

/-- Both polynomial update primitives are literally the original actual
parameterized source-model operations, including compaction. -/
theorem ledger_update_original (D : LedgerLinearData R)
    (U : Type u) [CommRing U] [Algebra R U]
    (op : SemanticChanges.CopyingLedgerExamples.OperationName.{u}) (v : Fin 2 → U) (a : U) :
    (match op with
      | .apply => ((ledgerNaturalModel D).evaluate U).obj.total .splitApply
          (Assignment.cons v (Assignment.cons (fun _ => a) Assignment.empty))
      | .compact => ((ledgerNaturalModel D).evaluate U).obj.total .splitCompact
          (Assignment.cons v (Assignment.cons (fun _ => a) Assignment.empty))) =
      (D.val.sourceModel U).obj.total op
        (Assignment.cons v (Assignment.cons a Assignment.empty)) := by
  cases op <;> funext j <;> rfl

/-- The polynomial split observation is the original module-model readout. -/
theorem ledger_observation_original (D : LedgerLinearData R)
    (U : Type u) [CommRing U] [Algebra R U] (v : Fin 2 → U) :
    ((ledgerNaturalModel D).evaluate U).obj.quantity .splitRead
      (Assignment.cons v Assignment.empty) (0 : Fin 1) =
        (D.val.sourceModel U).obj.quantity PUnit.unit (Assignment.cons v Assignment.empty) := rfl

/-- Every independently supplied six-coefficient point is generated and recovered
as an entire actual model; p, i and j are not restricted to a chosen fiber. -/
theorem ledger_six_coefficients_model_recovers (x : LedgerCoefficients R) :
    primitiveRecordEvaluateModel (sig := ledgerSignature) (rank := ledgerRank) (R := R)
      ledgerDegree ledgerEquation (ledgerQuotedModel (ledgerLinearEquiv (R := R) x)) =
        ledgerNaturalModel (ledgerLinearEquiv (R := R) x) := ledgerQuotedModel_recovers _

/-- The actual polynomial p primitive preserves every original execution word.
This consumes the completed native all-word theorem without defining a new
execution evaluator or replacing compaction by an atomic update. -/
theorem ledger_project_all_words (lam mu : R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hx : ((Ledger.split R lam mu).run w x).Dom) :
    ((ledgerNaturalModel (ledgerSplitData lam mu)).evaluate R).obj.total .project
      (Assignment.cons ((finTwoArrowEquiv R).symm
        (((Ledger.split R lam mu).run w x).get hx)) Assignment.empty) (0 : Fin 1) =
      ((Ledger.atomic R).run ((Ledger.translation R).word w) (x.1 + x.2)).get
        (run_dom_forward (Ledger.projection R lam mu)
          (Ledger.projection_forward R lam mu) w x hx) :=
  (ledger_project_nativeArrow (ledgerSplitData lam mu) R _).trans
    (ledgerSplit_nativeArrow_all_words lam mu w x hx)

/-- The retained split observation reads the same whole original execution,
including the empty word and all original compaction steps. -/
theorem ledger_observation_all_words (lam mu : R)
    (w : @Quiver.Path (Ledger.SplitSort R) (Ledger.splitQuiver R)
      Ledger.SplitSort.state Ledger.SplitSort.state)
    (x : R × R) (hx : ((Ledger.split R lam mu).run w x).Dom) :
    ((ledgerNaturalModel (ledgerSplitData lam mu)).evaluate R).obj.quantity .splitRead
      (Assignment.cons ((finTwoArrowEquiv R).symm
        (((Ledger.split R lam mu).run w x).get hx)) Assignment.empty) (0 : Fin 1) =
      Ledger.atomicRead R (((Ledger.atomic R).run ((Ledger.translation R).word w)
        (Ledger.splitRead R x)).get
        (run_dom_forward (Ledger.projection R lam mu)
          (Ledger.projection_forward R lam mu) w x hx)) :=
  (ledgerSplit_nativeArrow_all_word_observations lam mu w x hx).symm

/-- The whole ledger record has four genuinely finite original carrier roles. -/
instance ledgerSortFinite : Finite LedgerSort.{u} := by
  let index : LedgerSort.{u} → Fin 4
    | .split => 0 | .single => 1 | .parameter => 2 | .value => 3
  exact Finite.of_injective index (by
    intro a b h
    cases a <;> cases b <;> first | rfl | simp [index] at h)

/-- Both original primitive-preservation Laws are retained in the finite input. -/
instance ledgerLawFinite : Finite SemanticChanges.CopyingLedgerExamples.OperationName.{u} := by
  let index : SemanticChanges.CopyingLedgerExamples.OperationName.{u} → Fin 2
    | .apply => 0 | .compact => 1
  exact Finite.of_injective index (by
    intro a b h
    cases a <;> cases b <;> first | rfl | simp [index] at h)

/-- The fixed carrier declaration retains the actual external parameter
and the actual common observed value, with no extra primitive equations. -/
def ledgerFixedSignature : Signature.{u} where
  SortType := {s : LedgerSort.{u} // s = .parameter ∨ s = .value}
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- 固定台帳署名には関係記号がない。 -/
instance : IsEmpty ledgerFixedSignature.Rel := inferInstanceAs (IsEmpty PEmpty)
/-- 固定台帳署名には部分写像記号がない。 -/
instance : IsEmpty ledgerFixedSignature.Partial := inferInstanceAs (IsEmpty PEmpty)

/-- The fixed roles are included literally, keeping the original named carriers. -/
def ledgerFixedNames : Subsignature ledgerFixedSignature ledgerSignature :=
  ⟨{ onSort := Subtype.val
     onTotal := fun f => nomatch f
     onRel := fun r => nomatch r
     onPartial := fun p => nomatch p
     onQuantity := fun q => nomatch q
     totalArity := fun f => nomatch f
     relInputs := fun r => nomatch r
     partialArity := fun p => nomatch p
     quantityArity := fun q => nomatch q },
    ⟨Subtype.val_injective, (fun f => nomatch f), (fun r => nomatch r),
      (fun p => nomatch p), (fun q => nomatch q)⟩⟩

/-- Fixed data consists of the original parameter and value carriers.
The rank function is the literal restriction of the whole original rank. -/
def ledgerFixedNatural (k : Type u) [CommRing k] :
    NaturalStructure k ledgerFixedSignature (fun s => ledgerRank s.val) where
  total f := nomatch f
  quantity q := nomatch q

/-- One whole model is assembled as a vertex; p is an actual primitive
between the original split and atomic state sorts, rather than an image premise. -/
def ledgerShape : FiniteDiagramPresentation.{u} where
  Vertex := PUnit.{u+1}
  quiver := ⟨fun _ _ => PEmpty.{u+1}⟩
  vertexFinite := inferInstance
  generatorFinite := by
    change Finite (Σ _ : PUnit.{u+1}, Σ _ : PUnit.{u+1}, PEmpty.{u+1})
    infer_instance
  RelationName := PEmpty.{u+1}
  relationFinite := inferInstance
  source r := nomatch r
  target r := nomatch r
  left r := nomatch r
  right r := nomatch r

/-- The finite whole-ledger input retains both original models, the actual
p primitive, both nonempty preservation Laws and the two fixed carrier roles. -/
def ledgerSpec (k : Type u) [CommRing k] : PolynomialDiagramSpec k where
  shape := ledgerShape
  signature _ := ledgerSignature
  sortFinite _ := ledgerSortFinite
  totalFinite _ := inferInstance
  quantityFinite _ := inferInstance
  relationEmpty _ := inferInstance
  partialEmpty _ := inferInstance
  LawName _ := SemanticChanges.CopyingLedgerExamples.OperationName.{u}
  lawFinite _ := inferInstance
  equation _ := ledgerEquation
  rank _ := ledgerRank
  degree _ := ledgerDegree
  interpretation e := nomatch e.2.2
  relationTyping r := nomatch r
  sharedSorts e := nomatch e.2.2
  sharedRanks e := nomatch e.2.2
  FixedBlock := PUnit.{u+1}
  fixedBlockFinite := inferInstance
  fixedVertex _ := PUnit.unit
  fixedSignature _ := ledgerFixedSignature
  fixedNames _ := ledgerFixedNames
  fixedRank _ := fun s => ledgerRank s.val
  fixedRanks _ _ := rfl
  fixedData _ := ledgerFixedNatural k
  InverseName := PEmpty.{u+1}
  inverseFinite := inferInstance
  inverseMark i := nomatch i
  Parameter := PEmpty.{u+1}
  parameterFinite := inferInstance
  parameterVertex p := nomatch p
  parameterSort p := nomatch p
  EquationName := PEmpty.{u+1}
  equationFinite := inferInstance
  UnitName := PEmpty.{u+1}
  unitFinite := inferInstance
  extraEquation e := nomatch e
  unitValue e := nomatch e

/-- The fixed carrier reduct is the original literal reduct on every algebra.
No independent fixed-data certificate is requested of the ledger input. -/
private theorem ledger_fixed_reduct (D : LedgerLinearData R)
    (U : Type u) [CommRing U] [Algebra R U] :
    ledgerFixedNames.val.restrict ((ledgerNaturalModel D).evaluate U).obj =
      ((ledgerFixedNatural R).baseChange (algebraMap R R)).toStructure U := by
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext f
    exact nomatch f
  · funext r
    exact nomatch r
  · funext p
    exact nomatch p
  · exact Function.hfunext (by rfl) (fun p _ _ => nomatch p)
  · funext q
    exact nomatch q

/-- Every independently given original ledger is an independent whole
semantic diagram before any syntax quote or coefficient extraction is chosen. -/
def ledgerDiagram (D : LedgerLinearData R) : SemanticDiagram (ledgerSpec R) R where
  models _ := ledgerNaturalModel D
  bounds _ := ledgerNaturalStructure_bounds D.val
  edge e := nomatch e.2.2
  shared e := nomatch e.2.2
  parameters p := nomatch p
  relations r := nomatch r
  fixed _ := ledger_fixed_reduct D
  equations e := nomatch e
  units e := nomatch e

/-- Actual whole arithmetic syntax for each independent six-coefficient ledger. -/
def ledgerSyntax (D : LedgerLinearData R) :
    SyntaxGroupoid (wholeDiagramPresentation (ledgerSpec R) (R := R)) :=
  wholeDiagramSyntaxObject (ledgerSpec R) (ledgerDiagram D).toCandidate

/-- Whole evaluation retains the original independent ledger and its fixed roles. -/
theorem ledgerSyntax_evaluation (D : LedgerLinearData R) :
    (wholeDiagramEvaluation (ledgerSpec R)).obj (ledgerSyntax D) = ledgerDiagram D :=
  wholeDiagramSyntaxObject_toCandidate (ledgerSpec R) (ledgerDiagram D)

/-- Literal endpoint recovery transports all morphisms, with its literal inverse. -/
private def endpointHomEquiv {C : Type*} [Category C]
    {x y x' y' : C} (p : x = x') (q : y = y') : (x ⟶ y) ≃ (x' ⟶ y') := by
  cases p
  cases q
  exact Equiv.refl _

/-- Every original ledger comparison and every generated comparison word
are recovered bijectively, using the established whole-diagram full faithfulness. -/
def ledgerNativeHomEquiv (D E : LedgerLinearData R) :
    (ledgerSyntax D ⟶ ledgerSyntax E) ≃
      WholeDiagramComparison (ledgerDiagram D) (ledgerDiagram E) :=
  (wholeDiagramNativeHomEquiv (ledgerSpec R) (ledgerSyntax D) (ledgerSyntax E)).trans
    (endpointHomEquiv (ledgerSyntax_evaluation D) (ledgerSyntax_evaluation E))

/-- The comparison-word correspondence ranges over every full GL satisfying
the original simultaneous primitive and fixed-role equations. -/
def ledgerMatrixHomEquiv (D E : LedgerLinearData R) :
    (ledgerSyntax D ⟶ ledgerSyntax E) ≃
      WholeDiagramMatrixComparison (ledgerDiagram D) (ledgerDiagram E) :=
  (ledgerNativeHomEquiv D E).trans (wholeDiagramMatrixHomEquiv _ _).symm

/-- All six independent original coefficient inputs inherit the same full-Hom
bijection; the fixed-projection lambda/mu fiber is only a special case. -/
def ledgerSixCoefficientHomEquiv (x y : LedgerCoefficients R) :
    (ledgerSyntax (ledgerLinearEquiv (R := R) x) ⟶
      ledgerSyntax (ledgerLinearEquiv (R := R) y)) ≃
      WholeDiagramMatrixComparison
        (ledgerDiagram (ledgerLinearEquiv (R := R) x))
        (ledgerDiagram (ledgerLinearEquiv (R := R) y)) :=
  ledgerMatrixHomEquiv _ _

/-- The original common observed-value carrier has identity comparison. -/
theorem ledger_comparison_value (D E : LedgerLinearData R)
    (a : WholeDiagramComparison (ledgerDiagram D) (ledgerDiagram E))
    (U : Type u) [CommRing U] [Algebra R U] (x : Fin 1 → U) :
    (a.vertexIso PUnit.unit).hom.app U .value x = x :=
  a.fixed PUnit.unit U ⟨.value, Or.inr rfl⟩ x

/-- The original external parameter carrier has identity comparison. -/
theorem ledger_comparison_parameter (D E : LedgerLinearData R)
    (a : WholeDiagramComparison (ledgerDiagram D) (ledgerDiagram E))
    (U : Type u) [CommRing U] [Algebra R U] (x : Fin 1 → U) :
    (a.vertexIso PUnit.unit).hom.app U .parameter x = x :=
  a.fixed PUnit.unit U ⟨.parameter, Or.inl rfl⟩ x

/-- Read the whole atomic quantity before substituting any diagram or
comparison. Its sole scalar coordinate is the original atomic state. -/
private theorem ledger_single_read_value (D : LedgerLinearData R)
    (U : Type u) [CommRing U] [Algebra R U]
    (xs : Assignment (fun s => Fin (ledgerRank s) → U) [.single]) :
    ((ledgerNaturalModel D).evaluate U).obj.quantity .singleRead xs = xs .here := by
  funext j
  change Fin 1 at j
  have j0 : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  rfl

/-- The complete split quantity is the original p readout at its actual
input. Finite rank-one output normalization is proved once, independently
of the whole finite specification. -/
private theorem ledger_split_read_value (D : LedgerLinearData R)
    (U : Type u) [CommRing U] [Algebra R U]
    (xs : Assignment (fun s => Fin (ledgerRank s) → U) [.split]) :
    ((ledgerNaturalModel D).evaluate U).obj.quantity .splitRead xs =
      (fun _ : Fin 1 => D.val.read U (xs .here)) := by
  funext j
  change Fin 1 at j
  have j0 : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  rfl

/-- The atomic state's identity readout and the fixed value role force the
atomic GL to be identity, while leaving every permissible split-state GL. -/
theorem ledger_comparison_single (D E : LedgerLinearData R)
    (a : WholeDiagramComparison (ledgerDiagram D) (ledgerDiagram E))
    (U : Type u) [CommRing U] [Algebra R U] (x : Fin 1 → U) :
    (a.vertexIso PUnit.unit).hom.app U .single x = x := by
  have h := (a.vertexIso PUnit.unit).quantity_comm U .singleRead
    (Assignment.cons x Assignment.empty)
  change (a.vertexIso PUnit.unit).hom.app U .value
    (((ledgerNaturalModel D).evaluate U).obj.quantity .singleRead
      (Assignment.cons x Assignment.empty)) =
    ((ledgerNaturalModel E).evaluate U).obj.quantity .singleRead
      ((Assignment.cons x Assignment.empty).map
        ((a.vertexIso PUnit.unit).hom.app U)) at h
  rw [ledger_single_read_value, ledger_single_read_value] at h
  change (a.vertexIso PUnit.unit).hom.app U .value x =
    (a.vertexIso PUnit.unit).hom.app U .single x at h
  rw [ledger_comparison_value D E a U x] at h
  exact h.symm

/-- In particular, the original p readout is preserved, not merely the
update and compaction directions. At fixed p this is the genuine p G = p condition. -/
theorem ledger_comparison_read (D E : LedgerLinearData R)
    (a : WholeDiagramComparison (ledgerDiagram D) (ledgerDiagram E))
    (U : Type u) [CommRing U] [Algebra R U] (x : Fin 2 → U) :
    E.val.read U ((a.vertexIso PUnit.unit).hom.app U .split x) = D.val.read U x := by
  have h := (a.vertexIso PUnit.unit).quantity_comm U .splitRead
    (Assignment.cons x Assignment.empty)
  change (a.vertexIso PUnit.unit).hom.app U .value
    (((ledgerNaturalModel D).evaluate U).obj.quantity .splitRead
      (Assignment.cons x Assignment.empty)) =
    ((ledgerNaturalModel E).evaluate U).obj.quantity .splitRead
      ((Assignment.cons x Assignment.empty).map
        ((a.vertexIso PUnit.unit).hom.app U)) at h
  rw [ledger_split_read_value, ledger_split_read_value] at h
  change (a.vertexIso PUnit.unit).hom.app U .value (fun _ => D.val.read U x) =
    (fun _ => E.val.read U ((a.vertexIso PUnit.unit).hom.app U .split x)) at h
  rw [ledger_comparison_value D E a U] at h
  exact (congrFun h (0 : Fin 1)).symm

/-- At the original fixed p=(1,1), a comparison cannot negate the first
basis vector. This is the original p G=p condition, independent of directions. -/
theorem ledger_fixed_projection_rejects_first_sign
    (a : WholeDiagramComparison
      (ledgerDiagram (ledgerSplitData (0 : ℤ) 0))
      (ledgerDiagram (ledgerSplitData (0 : ℤ) 0))) :
    (a.vertexIso PUnit.unit).hom.app ℤ .split ![1, 0] ≠ ![-1, 0] := by
  intro sign
  have h := ledger_comparison_read (ledgerSplitData (0 : ℤ) 0)
    (ledgerSplitData (0 : ℤ) 0) a ℤ ![1, 0]
  rw [sign] at h
  have read (v : Fin 2 → ℤ) :
      (ledgerSplitData (0 : ℤ) 0).val.read ℤ v = v 0 + v 1 :=
    ledgerSplit_nativeArrow_state 0 0 ℤ v
  rw [read, read] at h
  norm_num at h

/-- Every original ledger identity has an actual comparison word; full
faithfulness recovers its entire native comparison rather than its image only. -/
def ledgerIdentityWord (D : LedgerLinearData R) : ledgerSyntax D ⟶ ledgerSyntax D :=
  (ledgerNativeHomEquiv D D).symm (WholeDiagramComparison.refl (ledgerDiagram D))

/-- The generated identity word retains both original fixed roles and all
original p/i/j primitives. -/
theorem ledgerIdentityWord_recovers (D : LedgerLinearData R) :
    ledgerNativeHomEquiv D D (ledgerIdentityWord D) =
      WholeDiagramComparison.refl (ledgerDiagram D) :=
  (ledgerNativeHomEquiv D D).apply_symm_apply _

end SHIGURE.ConstrainedChanges.LedgerWholeComparisons

namespace SHIGURE.ConstrainedChanges.PolynomialTermRuleTransport

open MvPolynomial PolynomialRealizations PolynomialExpressionRules

variable {R I J : Type u} [CommRing R]

/-- Regard an actual closed arithmetic tree as an open tree without using
any of its ambient placeholders. Definition 8.5 permits nullary generators. -/
def closedArithmeticOpen {ι : Type*} (Γ : ι → arithmeticShape.TypeName) :
    {t : arithmeticShape.TypeName} → RuleExpr (arithmeticRules R I) t →
      OpenRuleExpr (arithmeticRules R I) Γ t
  | _, .app r p children => .app r p (fun j => closedArithmeticOpen Γ (children j))

/-- The open version is evaluated through precisely the original arithmetic
rule domains; the unused placeholders introduce no model assumptions. -/
theorem closedArithmeticOpen_evaluates {ι : Type*} (Γ : ι → arithmeticShape.TypeName)
    (values : (j : ι) → (arithmeticRules R I).Data (Γ j))
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t) :
    OpenRuleEvaluates values (closedArithmeticOpen Γ e) (evaluate e) := by
  induction e with
  | app r p children ih =>
    cases r with
    | constant =>
      exact OpenRuleEvaluates.app _ p _ (fun j => Fin.elim0 j)
        (fun j => Fin.elim0 j) (Set.mem_univ _)
    | indeterminate =>
      exact OpenRuleEvaluates.app _ p _ (fun j => Fin.elim0 j)
        (fun j => Fin.elim0 j) (Set.mem_univ _)
    | add => exact OpenRuleEvaluates.app _ p _ (fun j => evaluate (children j)) ih (Set.mem_univ _)
    | multiply => exact OpenRuleEvaluates.app _ p _ (fun j => evaluate (children j)) ih (Set.mem_univ _)

/-- A source coordinate is replaced by an actual arithmetic tree for the
specified target polynomial. The coordinate types may have different cardinalities;
this is expression substitution, rather than a same-symbol RuleMap. -/
def polynomialSubstitution (replacement : I → MvPolynomial J R) :
    RuleExpressionSubstitution (arithmeticRules R I) (arithmeticRules R J) where
  onType := id
  rule
    | ArithmeticRule.constant, c => OpenRuleExpr.app (R := arithmeticRules R J)
        ArithmeticRule.constant c (fun j => Fin.elim0 j)
    | ArithmeticRule.indeterminate, i => closedArithmeticOpen _ (quote (replacement i))
    | ArithmeticRule.add, p => .app ArithmeticRule.add p (fun j => .var j)
    | ArithmeticRule.multiply, p => .app ArithmeticRule.multiply p (fun j => .var j)

/-- The primitive substitution is sound by the original C/X/add/mul evaluator.
In particular a variable replacement is generated by a full finite target tree. -/
theorem polynomialSubstitution_sound (replacement : I → MvPolynomial J R) :
    RuleExpressionSubstitutionSound (polynomialSubstitution replacement)
      (fun _ p => MvPolynomial.aeval replacement p) := by
  intro r p values defined
  cases r with
  | constant =>
    change OpenRuleEvaluates _
      (OpenRuleExpr.app (R := arithmeticRules R J) ArithmeticRule.constant p
        (fun j => Fin.elim0 j)) (MvPolynomial.aeval replacement (C (show R from p)))
    rw [MvPolynomial.aeval_C]
    exact OpenRuleEvaluates.app (R := arithmeticRules R J) ArithmeticRule.constant p
      (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
      (Set.mem_univ _)
  | indeterminate =>
    change OpenRuleEvaluates (fun j => MvPolynomial.aeval replacement (values j))
      (closedArithmeticOpen _ (quote (replacement p)))
      (MvPolynomial.aeval replacement (X (show I from p)))
    rw [MvPolynomial.aeval_X]
    simpa only [evaluate_quote] using
      (closedArithmeticOpen_evaluates _ (fun j => MvPolynomial.aeval replacement (values j))
        (quote (replacement p)))
  | add =>
    change OpenRuleEvaluates (fun j => MvPolynomial.aeval replacement (values j))
      (OpenRuleExpr.app (R := arithmeticRules R J) ArithmeticRule.add p (fun j => .var j))
      (MvPolynomial.aeval replacement
        ((show MvPolynomial I R from values (0 : Fin 2)) +
          (show MvPolynomial I R from values (1 : Fin 2))))
    rw [map_add]
    exact OpenRuleEvaluates.app (R := arithmeticRules R J) ArithmeticRule.add p
      (fun j => .var j) (fun j => MvPolynomial.aeval replacement (values j))
      (fun j => OpenRuleEvaluates.var j) (Set.mem_univ _)
  | multiply =>
    change OpenRuleEvaluates (fun j => MvPolynomial.aeval replacement (values j))
      (OpenRuleExpr.app (R := arithmeticRules R J) ArithmeticRule.multiply p (fun j => .var j))
      (MvPolynomial.aeval replacement
        ((show MvPolynomial I R from values (0 : Fin 2)) *
          (show MvPolynomial I R from values (1 : Fin 2))))
    rw [map_mul]
    exact OpenRuleEvaluates.app (R := arithmeticRules R J) ArithmeticRule.multiply p
      (fun j => .var j) (fun j => MvPolynomial.aeval replacement (values j))
      (fun j => OpenRuleEvaluates.var j) (Set.mem_univ _)

/-- Whole arithmetic normalization follows from primitive soundness, without
requiring a whole-tree preservation certificate from the caller. -/
theorem polynomialSubstitution_evaluate (replacement : I → MvPolynomial J R)
    {t : arithmeticShape.TypeName} (e : RuleExpr (arithmeticRules R I) t) :
    evaluate ((polynomialSubstitution replacement).expression e) =
      MvPolynomial.aeval replacement (evaluate e) :=
  ruleEvaluates_unique (evaluate_evaluates _)
    ((polynomialSubstitution replacement).expression_evaluates _
      (polynomialSubstitution_sound replacement) (evaluate_evaluates e))

variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial]
  {rank : sig.SortType → ℕ} {Γ Δ : List sig.SortType} {s : sig.SortType}

/-- Actual capture-free Part I substitution supplies every replacement
polynomial, including its original repeated variables and strict bindings. -/
def termSubstitution (A : NaturalStructure R sig rank) (θ : Substitution sig Γ Δ) :=
  polynomialSubstitution (A.termArgumentsPolynomial (fun i => θ i))

/-- The genuine target trees recover the polynomial of the original substituted
term. The equality uses the native term evaluator's proved substitution theorem. -/
theorem termSubstitution_evaluate (A : NaturalStructure R sig rank)
    (θ : Substitution sig Γ Δ) (t : Term sig Γ s) (j : Fin (rank s)) :
    evaluate ((termSubstitution A θ).expression (quote (A.termPolynomial t j))) =
      A.termPolynomial (t.substitute θ) j := by
  unfold termSubstitution
  rw [polynomialSubstitution_evaluate, evaluate_quote, MvPolynomial.aeval_eq_bind₁]
  exact (A.termPolynomial_substitute t θ j).symm

/-- This connects the generated tree to every actual coefficient algebra and
input assignment; it is not equality only at generic coefficients. -/
theorem termSubstitution_aeval (A : NaturalStructure R sig rank)
    (θ : Substitution sig Γ Δ) (t : Term sig Γ s) (j : Fin (rank s))
    (K : Type u) [CommRing K] [Algebra R K]
    (xs : Assignment (fun a => Fin (rank a) → K) Δ) :
    MvPolynomial.aeval (assignmentCoordinatesEquiv rank K Δ xs)
      (evaluate ((termSubstitution A θ).expression (quote (A.termPolynomial t j)))) =
        (t.substitute θ).totalValue (A.toStructure K) xs j := by
  rw [termSubstitution_evaluate]
  exact A.termPolynomial_aeval (t.substitute θ) K xs j

end SHIGURE.ConstrainedChanges.PolynomialTermRuleTransport
namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k}

/-- Canonical declaration names for the actual finite input. Every authored
polynomial Law is required; its original typed terms are kept literally. -/
def diagramPresentation (P : PolynomialDiagramSpec k) (v : P.shape.Vertex) :
    PrimitivePresentation.{u} where
  signature := P.signature v
  laws := ⟨P.LawName v, fun l => (P.equation v l).toLaw, fun _ => .required⟩
  derived _ h := by cases h

/-- The declaration of every original bounded coefficient, rectangular
state-matrix entry and retained parameter decides coordinate retention. -/
def retainedDiagramCoordinates (P : PolynomialDiagramSpec k)
    (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v)) :
    Set P.Coordinate
  | .inl ⟨v, .inl ⟨f, _⟩⟩ => Declaration.total f ∈ (U v).declarations
  | .inl ⟨v, .inr ⟨q, _⟩⟩ => Declaration.quantity q ∈ (U v).declarations
  | .inr (.inl ⟨e, s, _, _⟩) => Declaration.sort s ∈ (U e.1).declarations ∧
      Declaration.sort ((P.interpretation e).onSort s) ∈ (U e.2.1).declarations
  | .inr (.inr ⟨p, _⟩) => Declaration.sort (P.parameterSort p) ∈
      (U (P.parameterVertex p)).declarations

/-- A coordinate-supported extra polynomial is read in its retained variables.
The support premise is the original finite set of variables, not an evaluation
or vanishing certificate. -/
def retainedPolynomial (kept : Set P.Coordinate) (p : MvPolynomial P.Coordinate k)
    (support : (↑p.vars : Set P.Coordinate) ⊆ kept) : MvPolynomial kept k :=
  Classical.choose (MvPolynomial.exists_rename_eq_of_vars_subset_range p
    (fun i : kept => i.val) Subtype.val_injective (by
      intro i hi
      exact ⟨⟨i, support hi⟩, rfl⟩))

/-- Re-expanding a retained polynomial returns its whole original polynomial.
No omitted variable is assigned an arbitrary semantic value. -/
theorem rename_retainedPolynomial (kept : Set P.Coordinate)
    (p : MvPolynomial P.Coordinate k) (support : (↑p.vars : Set P.Coordinate) ⊆ kept) :
    MvPolynomial.rename Subtype.val (retainedPolynomial kept p support) = p :=
  Classical.choose_spec (MvPolynomial.exists_rename_eq_of_vars_subset_range p
    (fun i : kept => i.val) Subtype.val_injective (by
      intro i hi
      exact ⟨⟨i, support hi⟩, rfl⟩))

/-- All-algebra evaluation commutes with keeping only the actually used
coordinates, including arbitrary higher-degree extra and unit polynomials. -/
theorem retainedPolynomial_aeval (kept : Set P.Coordinate)
    (p : MvPolynomial P.Coordinate k) (support : (↑p.vars : Set P.Coordinate) ⊆ kept)
    (x : P.Coordinate → R) :
    MvPolynomial.aeval (fun i : kept => x i.val) (retainedPolynomial kept p support) =
      MvPolynomial.aeval x p := by
  calc
    _ = MvPolynomial.aeval x
        (MvPolynomial.rename Subtype.val (retainedPolynomial kept p support)) :=
      (MvPolynomial.aeval_rename Subtype.val x _).symm
    _ = _ := congrArg (MvPolynomial.aeval x) (rename_retainedPolynomial kept p support)

/-- The original independent object supplies zero of every retained extra
condition; the scalar is recovered from its retained native coordinates. -/
theorem retained_extraEquation (D : SemanticDiagram P R) (kept : Set P.Coordinate)
    (i : P.EquationName)
    (support : (↑(P.extraEquation i).vars : Set P.Coordinate) ⊆ kept) :
    MvPolynomial.aeval (fun j : kept => D.toNaturalDiagramData.coordinates j.val)
      (retainedPolynomial kept (P.extraEquation i) support) = 0 :=
  (retainedPolynomial_aeval kept (P.extraEquation i) support _).trans (D.equations i)

/-- The retained unit is the same scalar as the original unit. No comparison
invariance of an arbitrary coordinate polynomial is inferred. -/
theorem retained_unitValue (D : SemanticDiagram P R) (kept : Set P.Coordinate)
    (i : P.UnitName)
    (support : (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ kept) :
    IsUnit (MvPolynomial.aeval (fun j : kept => D.toNaturalDiagramData.coordinates j.val)
      (retainedPolynomial kept (P.unitValue i) support)) := by
  rw [retainedPolynomial_aeval]
  exact D.units i

/-- Every original inverse variable is retained with its exact unit equation.
This is a readout from the actual candidate's original equations. -/
theorem retained_unitInverse (c : CandidateDiagram P R) (kept : Set P.Coordinate)
    (i : P.UnitName)
    (support : (↑(P.unitValue i).vars : Set P.Coordinate) ⊆ kept) :
    c.unitInverse i * MvPolynomial.aeval (fun j : kept => c.data.coordinates j.val)
      (retainedPolynomial kept (P.unitValue i) support) = 1 := by
  rw [retainedPolynomial_aeval]
  exact c.unitEquation i

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)

/-- The actual finite diagram's declaration presentation remains polynomial. -/
instance diagramPresentationRelEmpty : IsEmpty (diagramPresentation P v).signature.Rel :=
  inferInstanceAs (IsEmpty (P.signature v).Rel)

/-- No partial symbol is introduced by naming the original equation Laws. -/
instance diagramPresentationPartialEmpty : IsEmpty (diagramPresentation P v).signature.Partial :=
  inferInstanceAs (IsEmpty (P.signature v).Partial)

/-- A selected primitive remains one of the original finite total names. -/
instance selectedDiagramTotalFinite (U : DeclarationContext (diagramPresentation P v)) :
    Finite (Selected.signature U).Total :=
  Finite.of_injective
    (fun f : (Selected.signature U).Total => (show (P.signature v).Total from f.val))
    (fun _ _ h => Subtype.ext h)

/-- Selected quantities likewise form a subtype of the original finite family. -/
instance selectedDiagramQuantityFinite (U : DeclarationContext (diagramPresentation P v)) :
    Finite (Selected.signature U).Quantity :=
  Finite.of_injective
    (fun q : (Selected.signature U).Quantity => (show (P.signature v).Quantity from q.val))
    (fun _ _ h => Subtype.ext h)

variable {P v}

/-- Select one literal equation over an abstract presentation. Keeping its
signature abstract avoids expanding the finite diagram specification while
constructing the original context and term-retention proofs. -/
def selectEquationCore {Q : PrimitivePresentation.{u}} (U : DeclarationContext Q)
    (E : ActualPolynomialEquation Q.signature)
    (support : Declaration.lawBody E.toLaw ⊆ U.declarations) :
    ActualPolynomialEquation (Selected.signature U) :=
  let hΓ := DeclarationContext.lawSortSupport support
  let heq := DeclarationContext.lawConclusionSupport support
  let hs := Selected.termEq_support E.left E.right heq
  { context := Selected.context E.context hΓ
    result := ⟨E.result, hs.1⟩
    left := Selected.selectTerm E.left hΓ hs.1 hs.2.1
    right := Selected.selectTerm E.right hΓ hs.1 hs.2.2 }

/-- The abstract term selection returns exactly the selected original Law,
with no semantic hypothesis or new Law certificate. -/
theorem selectEquationCore_toLaw {Q : PrimitivePresentation.{u}} (U : DeclarationContext Q)
    (E : ActualPolynomialEquation Q.signature)
    (support : Declaration.lawBody E.toLaw ⊆ U.declarations) :
    (selectEquationCore U E support).toLaw = Selected.selectLaw E.toLaw support := by
  dsimp only [selectEquationCore, ActualPolynomialEquation.toLaw, Law.equality, Selected.selectLaw]
  rw [Selected.selectFormula_truth, Selected.selectFormula_termEq]

/-- Retype both original terms of each retained required equation into the
actual selected signature. No Law is dropped or replaced by a scalar premise. -/
def selectedEquation (U : DeclarationContext (diagramPresentation P v))
    (l : (Selected.theory U).LawName) : ActualPolynomialEquation (Selected.signature U) :=
  selectEquationCore U (P.equation v l.val.val)
    (Declaration.lawBody_subset_of_mem l.val.property)

/-- The selected polynomial equation is exactly the original selected Law,
including its original context and both ordered terms. -/
theorem selectedEquation_toLaw (U : DeclarationContext (diagramPresentation P v))
    (l : (Selected.theory U).LawName) :
    (selectedEquation U l).toLaw = (Selected.theory U).law l :=
  selectEquationCore_toLaw U (P.equation v l.val.val)
    (Declaration.lawBody_subset_of_mem l.val.property)

/-- A supported selected model becomes the actual finite polynomial equation
model solely by retyping its original Law proofs. All operations remain native. -/
def selectedEquationModel (U : DeclarationContext (diagramPresentation P v))
    {rank : (Selected.signature U).SortType → ℕ}
    (A : NaturalModel R (Selected.theory U) rank) :
    NaturalModel R (equationTheory (selectedEquation U)) rank :=
  ⟨A.val, fun K _ _ l => by
    change (selectedEquation U l).toLaw.Holds (A.val.toStructure K)
    rw [selectedEquation_toLaw]
    exact A.property K l⟩

/-- The bridge keeps every original primitive, rather than reconstructing a
model from a chosen coefficient image or a new model certificate. -/
theorem selectedEquationModel_val (U : DeclarationContext (diagramPresentation P v))
    {rank : (Selected.signature U).SortType → ℕ}
    (A : NaturalModel R (Selected.theory U) rank) :
    (selectedEquationModel U A).val = A.val := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} {v : P.shape.Vertex}
  {U V : DeclarationContext (diagramPresentation P v)}
  {rank : (Selected.signature V).SortType → ℕ}

/-- Actual Hpoly generation after supported declaration restriction. Every
selected Law is the original retained term equation, as proved above; degree
bounds come from native restriction of the entire original bounded family. -/
def supportedVertexCandidate (inside : U ≤ V)
    (A : NaturalModel R (Selected.theory V) rank)
    (degree : PrimitiveDegreeBounds (Selected.signature V))
    (bounded : A.val.HasDegreeBounds degree) :=
  primitiveRecordQuoteModel (degree.restrict (Selected.namesOfLE inside)) (selectedEquation U)
    (selectedEquationModel U (A.contextRestrict inside))
    (bounded.restrict (Selected.namesOfLE inside))

/-- Whole arithmetic evaluation recovers the independent restricted model,
with the original selected Law retyping bridge and every retained operation. -/
theorem supportedVertexCandidate_evaluate (inside : U ≤ V)
    (A : NaturalModel R (Selected.theory V) rank)
    (degree : PrimitiveDegreeBounds (Selected.signature V))
    (bounded : A.val.HasDegreeBounds degree) :
    primitiveRecordEvaluateModel (degree.restrict (Selected.namesOfLE inside)) (selectedEquation U)
      (supportedVertexCandidate inside A degree bounded) =
        selectedEquationModel U (A.contextRestrict inside) :=
  primitiveRecordEvaluateModel_quoteModel _ _ _ _

/-- The actual all-algebra retained primitive family is recovered, independent
of the generated syntax tree chosen by the arithmetic quotation theorem. -/
theorem supportedVertexCandidate_evaluate_val (inside : U ≤ V)
    (A : NaturalModel R (Selected.theory V) rank)
    (degree : PrimitiveDegreeBounds (Selected.signature V))
    (bounded : A.val.HasDegreeBounds degree) :
    (primitiveRecordEvaluateModel (degree.restrict (Selected.namesOfLE inside)) (selectedEquation U)
      (supportedVertexCandidate inside A degree bounded)).val =
        (A.contextRestrict inside).val :=
  congrArg Subtype.val (supportedVertexCandidate_evaluate inside A degree bounded)

/-- Coefficient change and context restriction agree on the whole generated
vertex, not just its displayed low-degree coordinates. -/
theorem supportedVertexCandidate_baseChange {S : Type u} [CommRing S]
    (inside : U ≤ V) (A : NaturalModel R (Selected.theory V) rank)
    (degree : PrimitiveDegreeBounds (Selected.signature V))
    (bounded : A.val.HasDegreeBounds degree) (b : R →+* S) :
    (primitiveRecordEvaluateModel (degree.restrict (Selected.namesOfLE inside)) (selectedEquation U)
      (supportedVertexCandidate inside (A.baseChange b) degree (NaturalStructure.HasDegreeBounds.baseChange degree bounded b))).val =
      ((primitiveRecordEvaluateModel (degree.restrict (Selected.namesOfLE inside)) (selectedEquation U)
        (supportedVertexCandidate inside A degree bounded)).baseChange b).val := by
  rw [supportedVertexCandidate_evaluate, supportedVertexCandidate_evaluate]
  change ((A.baseChange b).contextRestrict inside).val =
    ((A.contextRestrict inside).baseChange b).val
  exact congrArg Subtype.val (A.contextRestrict_baseChange inside b).symm

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

namespace SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals

open CategoryTheory MvPolynomial PolynomialRealizations DeclarationContext
  SemanticChanges SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PolynomialDiagramSpec k} {a b : P.shape.Vertex}
  (U : DeclarationContext (diagramPresentation P a))
  (V : DeclarationContext (diagramPresentation P b))

/-- Transport an actual derivation between literal theories on one abstract
signature and one Law-name type. Only the required-Law nodes are retyped;
this dependent recursive core keeps the original proof-tree structure. -/
def retypeDerivationCore {sig : Signature.{u}} {L : Type u}
    (laws₀ laws₁ : L → Law sig) (same : ∀ l, laws₀ l = laws₁ l) :
    {Γ : List sig.SortType} → {p q : Formula sig Γ} →
      Derivation (⟨sig, L, laws₀⟩ : Theory) p q →
        Derivation (⟨sig, L, laws₁⟩ : Theory) p q
  | _, _, _, .refl p => Derivation.refl (T := (⟨sig, L, laws₁⟩ : Theory)) p
  | _, _, _, .cut d e => Derivation.cut (T := (⟨sig, L, laws₁⟩ : Theory)) (retypeDerivationCore laws₀ laws₁ same d)
      (retypeDerivationCore laws₀ laws₁ same e)
  | _, _, _, .required l => by
      change Derivation (⟨sig, L, laws₁⟩ : Theory) (laws₀ l).input (laws₀ l).conclusion
      rw [same l]
      exact Derivation.required (T := (⟨sig, L, laws₁⟩ : Theory)) l
  | _, _, _, .graph ax => Derivation.graph (T := (⟨sig, L, laws₁⟩ : Theory)) ax
  | _, _, _, .rename ρ d => Derivation.rename (T := (⟨sig, L, laws₁⟩ : Theory)) ρ (retypeDerivationCore laws₀ laws₁ same d)
  | _, _, _, .truth p => Derivation.truth (T := (⟨sig, L, laws₁⟩ : Theory)) p
  | _, _, _, .falsehood p => Derivation.falsehood (T := (⟨sig, L, laws₁⟩ : Theory)) p
  | _, _, _, .andLeft p q => Derivation.andLeft (T := (⟨sig, L, laws₁⟩ : Theory)) p q
  | _, _, _, .andRight p q => Derivation.andRight (T := (⟨sig, L, laws₁⟩ : Theory)) p q
  | _, _, _, .andIntro d e => Derivation.andIntro (T := (⟨sig, L, laws₁⟩ : Theory)) (retypeDerivationCore laws₀ laws₁ same d)
      (retypeDerivationCore laws₀ laws₁ same e)
  | _, _, _, .orLeft p q => Derivation.orLeft (T := (⟨sig, L, laws₁⟩ : Theory)) p q
  | _, _, _, .orRight p q => Derivation.orRight (T := (⟨sig, L, laws₁⟩ : Theory)) p q
  | _, _, _, .orElim d e => Derivation.orElim (T := (⟨sig, L, laws₁⟩ : Theory)) (retypeDerivationCore laws₀ laws₁ same d)
      (retypeDerivationCore laws₀ laws₁ same e)
  | _, _, _, .existsIntro p x => Derivation.existsIntro (T := (⟨sig, L, laws₁⟩ : Theory)) p x
  | _, _, _, .existsElim d => Derivation.existsElim (T := (⟨sig, L, laws₁⟩ : Theory)) (retypeDerivationCore laws₀ laws₁ same d)
  | _, _, _, .eqRefl x => Derivation.eqRefl (T := (⟨sig, L, laws₁⟩ : Theory)) x
  | _, _, _, .eqSubst p x y => Derivation.eqSubst (T := (⟨sig, L, laws₁⟩ : Theory)) p x y

/-- Relabel the Law leaves of the actual selected derivation tree by the
identical selected equations. Every structural node and every intermediate
formula is retained. This supplies the required primitive proofs after retyping. -/
def selectedEquationDerivation {Γ : List (Selected.signature U).SortType}
    {p q : Formula (Selected.signature U) Γ} (d : Derivation (Selected.theory U) p q) :
    Derivation (equationTheory (selectedEquation U)) p q :=
  retypeDerivationCore (Selected.theory U).law (fun l => (selectedEquation U l).toLaw)
    (fun l => (selectedEquation_toLaw U l).symm) d

/-- Retype the original supported representative using its exact replacement
terms, sort map and tree nodes. There is no new semantic preservation premise. -/
def selectedEquationInterpretation
    (I : Interpretation (Selected.theory U) (Selected.theory V)) :
    Interpretation (equationTheory (selectedEquation U)) (equationTheory (selectedEquation V)) where
  onSort := I.onSort
  translation := I.translation
  total f := selectedEquationDerivation V (I.total f)
  quantity q := selectedEquationDerivation V (I.quantity q)
  partialDefined p := selectedEquationDerivation V (I.partialDefined p)
  definedPartial p := selectedEquationDerivation V (I.definedPartial p)
  preserves l := by
    change Derivation (equationTheory (selectedEquation V))
      (I.translation.formula (selectedEquation U l).toLaw.input)
      (I.translation.formula (selectedEquation U l).toLaw.conclusion)
    rw [selectedEquation_toLaw]
    exact selectedEquationDerivation V (I.preserves l)

/-- The retyped finite diagram arrow has the original whole natural linear
family. Its actual primitive equations are the original ones on all algebras. -/
def selectedEquationChange (I : Interpretation (Selected.theory U) (Selected.theory V))
    {m : (Selected.signature U).SortType → ℕ} {n : (Selected.signature V).SortType → ℕ}
    {A : NaturalModel R (Selected.theory U) m} {B : NaturalModel R (Selected.theory V) n}
    (H : NaturalLinearPrimitiveChange I A B) :
    NaturalLinearPrimitiveChange (selectedEquationInterpretation U V I)
      (selectedEquationModel U A) (selectedEquationModel V B) :=
  ⟨H.val, fun K _ _ => {
    total := (H.property K).total
    quantity := (H.property K).quantity
    relation r := isEmptyElim r
    partialDomain p := isEmptyElim p
    partialValue p := isEmptyElim p }⟩

/-- This bridge retains every rectangular matrix and every all-algebra map;
the original rank family is never inferred from an isomorphism. -/
theorem selectedEquationChange_val (I : Interpretation (Selected.theory U) (Selected.theory V))
    {m : (Selected.signature U).SortType → ℕ} {n : (Selected.signature V).SortType → ℕ}
    {A : NaturalModel R (Selected.theory U) m} {B : NaturalModel R (Selected.theory V) n}
    (H : NaturalLinearPrimitiveChange I A B) :
    (selectedEquationChange U V I H).val = H.val := rfl

end SHIGURE.ConstrainedChanges.PolynomialSupportedTerminals
