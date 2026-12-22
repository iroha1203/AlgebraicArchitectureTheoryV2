import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueExample
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueEvaluated

/-! # Testing fixed observations in the conditional search of Theorem 23.2

## Implementation notes

Use the named choice of Theorem 22.2. Require the source quantity to be
false. The fixed names force the change to act identically. Prescribing
the whole source table would conceal why this single entry already
excludes every fixed identification at the true endpoint. With the same
admissible records, a constant evaluation and all values allowed, only
the identification test changes between the two searches.

The comparison rule checks equality of the raw records on their finite
entries. Fixing every state then forces both comparison maps to be the
identity. This rule also applies before testing the existential Law.
For the negative result use the graph at the nullary input, which rules
out every source table regardless of its other entries.
-/

namespace SHIGURE.FiniteDetermination.Search.FixedValueExample

open CategoryTheory Observation Labeling Reconstruction.ChoiceExample ConstrainedChanges

/-- The type and its comparison both use the identity interpretation. -/
def step : Steps labels (Discrete Unit) where
  src := 𝟭 _
  tgt := 𝟭 _
  word _ := Interpretation.identity augmented.theory
  square _ := rfl

/-- The catalogue of Theorem 23.2 contains one label and its identity comparison. -/
private def catalogue : Catalogue (Discrete Unit) where
  types := ⟨[⟨()⟩],fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
  typeEq x y := isTrue (Subsingleton.elim x y)
  comparisons x y :=
    ⟨[eqToHom (Subsingleton.elim x y)],fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
  equal _ _ f g := isTrue (Subsingleton.elim f g)

/-- All labelled interpretations are the identity on the same expansion. -/
private def theoryEquality : TheoryEquality labels :=
  ⟨fun _ _ => true,fun _ _ _ _ => iff_of_true rfl rfl⟩

/-- The selected witness is already the nullary quantity in the model. -/
private def witnesses : Batch (Discrete Unit) := ⟨catalogue.types,catalogue.comparisons⟩

/-- Read the input of a unary table on the two-element carrier. -/
private def unary (b : Bool) : Assignment input.frame.carrier [()] :=
  Assignment.cons b Assignment.empty

/-- Read the chosen quantity of the expanded signature. -/
private def choice (a : World input.frame) : Bool := a.quantity () Assignment.empty

/-- The complete pair of entries of a unary table. -/
private def pair {Y : Type} (f : Unit → Assignment input.frame.carrier [()] → Y) : Y × Y :=
  (f () (unary false),f () (unary true))

/-- Every input assignment is recovered from the head of its singleton tuple. -/
private theorem pair_injective {Y : Type} : Function.Injective (pair (Y := Y)) := by
  intro f g h
  funext i x
  cases i
  have cell : x = unary x.head := by
    rw [unary, ← Assignment.eq_empty x.tail, Assignment.cons_head_tail]
  rw [cell]
  cases x.head
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

/-- The unary and nullary entries of one raw endpoint. -/
private abbrev Cells := ((Bool × Bool) × (Bool × Bool)) × (Option Bool × Option Bool) × Bool

/-- Decidable equality for the seven displayed columns. -/
local instance : DecidableEq Cells := inferInstanceAs
  (DecidableEq (((Bool × Bool) × (Bool × Bool)) × (Option Bool × Option Bool) × Bool))

/-- The finite columns used by the comparison test. -/
private def cells (a : World input.frame) : Cells :=
  ((pair a.total,pair a.relation),pair a.partialOp,choice a)

/-- There is no restriction on the two unary inputs, and the slot is a singleton. -/
private theorem cells_injective : Function.Injective cells := by
  rintro ⟨t,r,p,q,z⟩ ⟨t',r',p',q',z'⟩ h
  simp only [cells,choice,Prod.mk.injEq] at h
  have et : t = t' := pair_injective h.1.1
  have er : r = r' := pair_injective h.1.2
  have ep : p = p' := pair_injective h.2.1
  have eq : q = q' := by
    funext i x
    cases i
    rw [Assignment.eq_empty x]
    exact h.2.2
  have ez : z = z' := by funext i; exact @Subsingleton.elim Unit _ (z i) (z' i)
  subst t' r' p' q' z'
  rfl

/-- Both tables and both entries of the raw change are compared. -/
private def key (x : step.Raw × Discrete Unit) : Cells × Cells × Bool × Bool :=
  (cells x.1.a,cells x.1.b,x.1.state () false,x.1.state () true)

/-- The single type index and the singleton auxiliary choice add no further fields. -/
private theorem key_injective : Function.Injective key := by
  rintro ⟨⟨⟨⟨⟩⟩,a,b,f⟩,⟨⟨⟩⟩⟩ ⟨⟨⟨⟨⟩⟩,c,d,g⟩,⟨⟨⟩⟩⟩ h
  simp only [key,Prod.mk.injEq] at h
  have ha := cells_injective h.1
  have hb := cells_injective h.2.1
  have hf : f = g := by
    funext s x
    cases s
    cases x
    · exact h.2.2.1
    · exact h.2.2.2
  subst c d g
  rfl

/-- The independent extra test of Definition 8.1 inspects only the source
quantity. The restriction to fixed names supplies the state equation. -/
private def policy : step.Admission (Discrete Unit) where
  extra := ⟨fun x => choice x.1.a = false,fun x => decide (choice x.1.a = false),
    fun _ => decide_eq_true_iff⟩
  compare x y := ⟨⟨fun _ => x = y,fun _ => decide (key x = key y),
    fun _ => decide_eq_true_iff.trans key_injective.eq_iff⟩,Procedure.free _,Procedure.free _⟩

/-- For these fully named states the joint test forces the entire change
to be the identity along with the requested choice. -/
theorem extra_iff (x : step.Raw × Discrete Unit) :
    (fixed.restrict policy).extra.condition x ↔
      x.1.state = (fun _ => id) ∧ choice x.1.a = false := by
  constructor
  · rintro ⟨hk,hq⟩
    exact ⟨funext fun s => funext fun y => Option.some.inj (hk ⟨s,y⟩ _ rfl),hq⟩
  · rintro ⟨e,hq⟩
    refine ⟨?_,hq⟩
    change fixed.Keeps x.1.tag x.1.tag
      (input.act input (Interpretation.identity augmented.theory) x.1.state)
    rw [e]
    exact fixed.keeps_id _

/-- The identity respects the raw graphs, relation and partial domain even
when the table violates the existential Law of the expansion. -/
private theorem identity_transports (i : Discrete Unit) (a : World input.frame) :
    labels.transports (𝟙 i) a a id := by
  refine ⟨Interpretation.identity augmented.theory,rfl,⟨fun _ => id,?_⟩,rfl⟩
  have read {Γ : List augmented.theory.signature.SortType}
      (xs : Assignment input.frame.carrier Γ) :
      (xs.mapSorts id).pull (fun v => v.mapSorts id) = xs :=
    Assignment.ext fun v => Assignment.mapSorts_apply id xs v
  constructor
  · intro op xs z hz
    exact ⟨xs,fun v => Assignment.mapSorts_apply id xs v,hz⟩
  · intro r xs hx
    change (xs.mapSorts id).pull (fun v => v.mapSorts id) ∈ a.model.relation r
    exact (congrArg (fun ys => ys ∈ a.model.relation r) (read xs)).mpr hx
  · intro p xs hx
    change (xs.mapSorts id).pull (fun v => v.mapSorts id) ∈ a.model.partialDomain p
    exact (congrArg (fun ys => ys ∈ a.model.partialDomain p) (read xs)).mpr hx

/-- Every raw record has its identity move before either endpoint Law is tested. -/
private theorem identity_joins (x : step.Raw × Discrete Unit) :
    (fixed.restrict policy).joins (Steps.Move.identity x) := by
  have a := identity_transports x.1.tag x.1.a
  have b := identity_transports x.1.tag x.1.b
  have k := fixed.keeps_id x.1.tag
  exact ⟨⟨⟨a,a⟩,⟨b,b⟩,rfl⟩,⟨⟨k,k⟩,⟨k,k⟩,rfl⟩,True.intro,True.intro⟩

/-- A permitted loop fixes every named state at each end. Its type and
auxiliary components are uniquely determined. -/
private theorem move_identity {x : step.Raw × Discrete Unit} (f : Steps.Move x x)
    (h : (fixed.restrict policy).joins f) : f = Steps.Move.identity x :=
  Steps.Move.ext (Subsingleton.elim _ _)
    (Equiv.ext fun z => fixed.fixes h.2.1.1.1 z (Set.mem_univ _))
    (Equiv.ext fun z => fixed.fixes h.2.1.2.1.1 z (Set.mem_univ _))
    (Subsingleton.elim _ _)

/-- The comparison rule and its restriction to fixed states meet the
raw groupoid and invariance requirements of Definition 8.1. -/
theorem policy_laws : (fixed.restrict policy).Laws where
  refl := identity_joins
  trans {x y z} f g hf hg := by
    have ex : x = y := hf.2.1.2.2
    have ey : y = z := hg.2.1.2.2
    subst y z
    rw [move_identity f hf,move_identity g hg]
    exact identity_joins _
  symm {x y} f hf := by
    have ex : x = y := hf.2.1.2.2
    subst y
    rw [move_identity f hf]
    exact identity_joins _
  invariant {x y} _ hf := by
    have ex : x = y := hf.2.1.2.2
    rw [ex]

/-- For the same actual record, the two possible fixed identifications are
the identity and the exchange from the named-choice example. -/
private def sample (b : Bool) : Conditional (step.atSide .source) (point b) :=
  let x : step.Raw := ⟨⟨()⟩,world false,world false,fun _ => id⟩
  ⟨⟨x,(step.scan.correct x).mp rfl⟩,by
    cases b
    · exact 𝟙 (point false)
    · exact exchange⟩

/-- Every fixed identification between candidate tables preserves the
selected value itself, because that name occurs at the nullary input. -/
theorem choice_eq {x : labels.Node} {b : Bool} (f : x ⟶ point b)
    (h : fixed.Preserves f) : choice x.value.val = b := by
  have e : f.2.val.1 () (choice x.value.val) = choice x.value.val :=
    Option.some.inj (h.1 ⟨(),choice x.value.val⟩ _ rfl)
  have hg := f.2.property.1.operation (.quantity ()) Assignment.empty
    (choice x.value.val) ((x.value.val.model.graph_quantity_iff () _ _).mpr rfl)
  obtain ⟨xs,_,hz⟩ := hg
  exact e.symm.trans (((world b).model.graph_quantity_iff () xs _).mp hz).symm

/-- The candidate change and the complete choices are independent of the
requested fixed endpoint. -/
private def entry (b : Bool) := (sample b,Discrete.mk ())

/-- The identity change with the selected false quantity passes the raw
test of Definition 8.1 in both experiments. -/
private theorem entry_valid (b : Bool) :
    (fixed.restrict policy).extra.condition ((entry b).1.step.raw,(entry b).2) :=
  (extra_iff _).mpr ⟨rfl,rfl⟩

/-- Exchanging both states sends the selected false value to true and
preserves the primitive graphs as a change over the identity theory. -/
private def switched : step.Solution :=
  let x : step.Raw := ⟨⟨()⟩,world false,world true,fun _ => Bool.not⟩
  ⟨x,(step.scan.correct x).mp rfl⟩

/-- Fixed names exclude the exchange as a change already at the raw test.
Both candidate changes pass the independent choice test. -/
theorem change_test :
    fixed.Keeps (sample false).step.source.index (sample false).step.target.index
      (sample false).step.act ∧
    (fixed.restrict policy).qualified ((sample false).step.raw,⟨()⟩) ∧
    policy.qualified (switched.raw,⟨()⟩) ∧
    ¬ fixed.Keeps switched.source.index switched.target.index switched.act ∧
    ¬ (fixed.restrict policy).qualified (switched.raw,⟨()⟩) := by
  have k : ¬ fixed.Keeps switched.source.index switched.target.index switched.act :=
    fun h => Bool.false_ne_true (Option.some.inj (h ⟨(),true⟩ _ rfl))
  exact ⟨(entry_valid false).1,⟨(sample false).step.valid,entry_valid false⟩,
    ⟨switched.valid,rfl⟩,k,fun h => k h.2.1⟩

/-- The original endpoint object, with its ambient identification. -/
private def marked (b : Bool) :=
  policy_laws.marked (step.atSide .source) (point b) (entry b) (entry_valid b)

/-- The identity and exchange have permitted theory components. Only the
first is an identification in the fixed-value problem of Chapter 7. -/
theorem endpoint_test :
    fixed.endpoint policy_laws .source (point false) (marked false).obj ∧
    policy_laws.named (step.atSide .source) (point true) (marked true).obj ∧
    ¬ fixed.endpoint policy_laws .source (point true) (marked true).obj :=
  ⟨(fixed.endpoint_obj_iff policy_laws .source (point false) (marked false)).mpr
    (fixed.preserves_id (point false)),
    (policy_laws.named_iff _ _ _).mpr ⟨marked true,rfl⟩,fun h => fixed_choice.2.2.1
      ((fixed.endpoint_obj_iff policy_laws .source (point true) (marked true)).mp h)⟩

/-- All evaluations take the same permitted value. The unrestricted
identification test retains the exchange in the ordinary model category. -/
private def ambient (b : Bool) :
    policy_laws.Evaluation (step.atSide .source) (point b) Unit :=
  ⟨fun _ => (),Set.univ,Procedure.free _⟩

/-- Evaluation in the ambient model category is constant on all comparisons. -/
private theorem ambient_sound (b : Bool) : (ambient b).Sound where
  invariant _ := rfl
  correct _ _ := Iff.rfl

/-- Execute the same primitive search with the ambient identification test. -/
def ordinary (b : Bool) :=
  Steps.Admission.Laws.Evaluation.run .source (point b) (ambient b)
    catalogue catalogue theoryEquality witnesses

/-- The unrestricted search includes the actual exchanged identification,
even after imposing the same raw tests and evaluation. -/
theorem ambient_found :
    (ordinary true).solve.positive = true ∧
    ∃ x ∈ (ordinary true).output.objects.values, x.data = entry true := by
  let x : (ambient true).Output := ⟨entry true,entry_valid true,True.intro⟩
  exact ⟨((ambient_sound true).run_positive catalogue catalogue theoryEquality witnesses).mpr
    ⟨(ambient_sound true).reading.obj x⟩,x,(ordinary true).output.objects.complete _,rfl⟩

/-- Execute the fixed-value algorithm on the same unrestricted primitive inventories. -/
def result (b : Bool) :=
  fixed.run policy_laws .source (point b) (ambient b).procedure
    catalogue catalogue theoryEquality witnesses

/-- The unchanged value procedure cannot restore the excluded identification. -/
theorem condition_test :
    (fixed.condition .source (point false) (ambient false).procedure).test (entry false) = true ∧
    (fixed.condition .source (point true) (ambient true).procedure).test (entry true) = false :=
  ⟨fixed_choice.1,fixed_choice.2.1⟩

/-- Two final scans of a common enumeration report the exact same candidate
at a common position, even if the enumeration repeats some entries. -/
private theorem compare_logs {I P B : Type} [Groupoid.{0} I] [Groupoid.{0} P]
    [Groupoid.{0} B] {L : Labeling.{0} I} (S : Steps L P) (a : L.Node)
    (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L) (w : Batch B)
    (d : ValueNames.{0,0,0,0} L) {H : S.Admission B} (h : (d.restrict H).Laws)
    (t : Procedure (Conditional (S.atSide .source) a × B))
    (x : Conditional (S.atSide .source) a × B)
    (hs : (h.restrictions (S.atSide .source) a t).objects.scan.failures x = [])
    (ht : (d.logScan h .source a t).failures x = [.fixedState]) :
    let e := Conditional.enumerate (S.atSide .source) a J (S.enumerate C)
    ∃ i : Nat, (product e w.objects).values[i]? = some x ∧
      (conditional S .source a J C eq w
        (h.restrictions (S.atSide .source) a t)).finalLog[i]? = some [] ∧
      (d.run h .source a t J C eq w).finalLog[i]? = some [.fixedState] := by
  let e := product (Conditional.enumerate (S.atSide .source) a J (S.enumerate C)) w.objects
  obtain ⟨i,hi,he⟩ := (h.restrictions (S.atSide .source) a t).objects.scan.position e x
  have hx : e.values[i.val]? = some x :=
    (List.getElem?_eq_getElem i.isLt).trans (congrArg some hi)
  refine ⟨i.val,hx,he.trans (congrArg some hs),?_⟩
  change (e.values.map (d.logScan h .source a t).failures)[i.val]? = some [.fixedState]
  rw [List.getElem?_map,hx,Option.map_some,ht]

/-- At the common position the exchange passes every ambient test. The fixed
run reports just the violated identification, with no evaluation failure. -/
theorem exchange_failure :
    let e := Conditional.enumerate (step.atSide .source) (point true) catalogue
      (step.enumerate catalogue)
    ∃ i : Nat, (product e witnesses.objects).values[i]? = some (entry true) ∧
      (ordinary true).finalLog[i]? = some [] ∧ (result true).finalLog[i]? = some [.fixedState] :=
  compare_logs step (point true) catalogue catalogue theoryEquality witnesses
    fixed policy_laws (ambient true).procedure (entry true) rfl rfl

/-- Replacing a named-state rejection by an evaluation rejection at the
same position changes the certificate without changing its length. -/
private theorem false_reason {A : Type} [Groupoid.{0} A] (r : Run A) {i : Nat}
    (hi : r.finalLog[i]? = some [.fixedState]) :
    r.replay (r.prefixLog,r.finalLog.set i [.evaluation]) = false := by
  obtain ⟨hlt,_⟩ := List.getElem?_eq_some_iff.mp hi
  apply Bool.eq_false_iff.mpr
  intro h
  have he : r.finalLog.set i [.evaluation] = r.finalLog :=
    congrArg Prod.snd ((r.replay_iff _).mp h).1
  have he' := congrArg (fun rows : Block => rows[i]?) he
  change (r.finalLog.set i [.evaluation])[i]? = r.finalLog[i]? at he'
  rw [List.getElem?_set_self hlt,hi] at he'
  contradiction

/-- Replay rejects a forged nonempty reason at the actual exchange witness,
even when all structural logs and all other final rows are unchanged. -/
theorem forged_reason :
    ∃ i : Nat, (result true).finalLog[i]? = some [.fixedState] ∧
      (result true).replay ((result true).prefixLog,
        (result true).finalLog.set i [.evaluation]) = false := by
  obtain ⟨i,_,_,hi⟩ := exchange_failure
  exact ⟨i,hi,false_reason _ hi⟩

/-- The qualifying identity identification gives a record in the computed list. -/
private def accepted : fixed.Output policy_laws .source (point false) (ambient false).procedure :=
  ⟨entry false,entry_valid false,fixed.preserves_id (point false),True.intro⟩

/-- The successful run lists the identity change and its comparison. -/
theorem positive :
    (result false).solve.positive = true ∧
    accepted ∈ (result false).output.objects.values ∧
    𝟙 accepted ∈ ((result false).output.arrows accepted accepted).values :=
  ⟨(result false).solve_iff.mpr ⟨accepted⟩,(result false).output.objects.complete _,
    ((result false).output.arrows _ _).complete _⟩

/-- Every surviving source would carry the selected false quantity
to the true endpoint while preserving its fixed name. -/
private theorem no_output :
    IsEmpty (fixed.Output policy_laws .source (point true) (ambient true).procedure) := by
  refine ⟨fun x => ?_⟩
  have ha : choice x.data.1.step.raw.a = false := x.valid.1.2
  exact Bool.false_ne_true (ha.symm.trans (choice_eq x.data.1.ident x.valid.2.1))

/-- At the opposite choice the finite algorithm rejects all tables and
replays the entire failure certificate, including its structural checks. -/
theorem negative :
    (result true).solve.positive = false ∧
    (result true).replay (result true).certificate = true :=
  ⟨Bool.eq_false_iff.mpr fun h => ((result true).solve_iff.mp h).elim no_output.false,
    (result true).check_certificate.mpr no_output⟩

/-- Construction 8.8 uses the very same constant evaluation restricted
to endpoint identifications preserving the prescribed names. -/
private noncomputable def evaluator (b : Bool) :=
  (fixed.endpoint policy_laws .source (point b)).ι ⋙ (ambient_sound b).evaluator

/-- The primitive evaluation test agrees on every qualified and fixed record
with the original unrestricted set of values. -/
private theorem evaluation_correct (b : Bool)
    (x : Conditional (step.atSide .source) (point b) × Discrete Unit)
    (hx : (fixed.restrict policy).extra.condition (x.1.step.raw,x.2))
    (hi : fixed.Preserves x.1.ident) :
    (ambient b).procedure.condition x ↔
      ((evaluator b).obj (fixed.marked policy_laws .source (point b) x hx hi)).as ∈
        (ambient b).values :=
  (ambient_sound b).correct x hx

/-- The decision and replay concern the actual evaluated solutions of
Construction 8.8 with all values allowed on both sides. -/
theorem evaluated_test :
    Nonempty (EvaluatedFiber (P := (fixed.endpoint policy_laws .source (point false)).FullSubcategory)
      (evaluator false) (ambient false).values) ∧
    IsEmpty (EvaluatedFiber (P := (fixed.endpoint policy_laws .source (point true)).FullSubcategory)
      (evaluator true) (ambient true).values) :=
  ⟨(fixed.run_positive policy_laws .source (point false) (ambient false).procedure
    (evaluator false) (ambient false).values (evaluation_correct false)
    catalogue catalogue theoryEquality witnesses).mp positive.1,
    ((fixed.run_replay policy_laws .source (point true) (ambient true).procedure
      (evaluator true) (ambient true).values (evaluation_correct true)
      catalogue catalogue theoryEquality witnesses (result true).certificate).mp negative.2).2⟩

end SHIGURE.FiniteDetermination.Search.FixedValueExample
