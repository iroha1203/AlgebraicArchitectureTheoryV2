import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationEvaluationRange
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationExamples

/-! # Testing raw admission and evaluated recovery in Theorem 23.2

## Implementation notes

Give the same two-state inventory two distinct discrete type names. This
separates actual isomorphisms of the endpoints from the permitted ones.
The record policy fixes primitive tables and their coordinates while allowing
a bijection carrying the selected witness. Identifying this witness with the
fixed parameter would hide failures of comparison invariance. The requested
value is read from the chosen fixed identification itself.
-/

namespace SHIGURE.FiniteDetermination.Search.EvaluationTests

open CategoryTheory Observation Labeling ConstrainedChanges Examples

/-- The actual two-state inventory and the two possible witness names. -/
private def two : Enumeration Bool := ⟨[false,true],fun b => by cases b <;> simp⟩

/-- The same theory and finite tables at two unrelated type labels. -/
private def labels : Labeling.{0} (Discrete Bool) where
  theory _ := OnePoint.theory
  input _ := OnePoint.input two
  word _ := Interpretation.identity OnePoint.theory
  word_id _ := rfl
  word_comp _ _ := (Category.id_comp (𝟙 OnePoint.theory)).symm

/-- The identity translation permits arbitrary noninvertible state maps. -/
private def S : Steps labels (Discrete Bool) where
  src := 𝟭 _
  tgt := 𝟭 _
  word _ := Interpretation.identity OnePoint.theory
  square _ := rfl

/-- An assignment of the unique unary input. -/
private def input (b : Bool) : Assignment (OnePoint.frame Bool).carrier [()] :=
  Assignment.cons b Assignment.empty

/-- Two truth values, two partial outputs, and one independent named value. -/
private abbrev Code := Bool × Bool × Option Bool × Option Bool × Bool

/-- All unary tables and the named entry together determine a world. -/
private def code (x : World (OnePoint.frame Bool)) : Code :=
  (x.relation () (input false),x.relation () (input true),
    x.partialOp () (input false),x.partialOp () (input true),x.slot ())

/-- The unary inventory has no unobserved coordinate. -/
private theorem code_injective : Function.Injective code := by
  rintro ⟨t,r,p,q,m⟩ ⟨t',r',p',q',m'⟩ h
  simp only [code,Prod.mk.injEq] at h
  have cell (x : Assignment (OnePoint.frame Bool).carrier [()]) : x = input x.head := by
    rw [input, ← Assignment.eq_empty x.tail, Assignment.cons_head_tail]
  have et : t = t' := by funext f; exact nomatch f
  have eq : q = q' := by funext f; exact nomatch f
  have em : m = m' := by funext i; cases i; exact h.2.2.2.2
  have er : r = r' := by
    funext i x
    cases i
    rw [cell x]
    cases x.head
    · exact h.1
    · exact h.2.1
  have ep : p = p' := by
    funext i x
    cases i
    rw [cell x]
    cases x.head
    · exact h.2.2.1
    · exact h.2.2.2.1
  subst t' r' p' q' m'
  rfl

/-- Equality of raw records is checked using their finite original entries. -/
private def key (x : S.Raw) : Bool × Code × Code × Bool × Bool :=
  (x.tag.as,code x.a,code x.b,x.state () false,x.state () true)

/-- Both states and both structural tables participate in record equality. -/
private theorem key_injective : Function.Injective key := by
  rintro ⟨⟨i⟩,a,b,f⟩ ⟨⟨j⟩,c,d,g⟩ e
  simp only [key,Prod.mk.injEq] at e
  obtain ⟨rfl,ea,eb,ef,eg⟩ := e
  have ha := code_injective ea
  have hb := code_injective eb
  have hf : f = g := by
    funext s x
    cases s
    cases x
    · exact ef
    · exact eg
  subst c d g
  rfl

/-- The first bit is a fixed parameter, the second is a selected witness
among the two names of the finite witness set. -/
private abbrev B := Choice (fun _ : Bool × Bool => Bool)

/-- Encode the prescribed pair of independent choices. -/
private def choices (p z : Bool) : B := ⟨p,z⟩

/-- Equality of the five small columns in the primitive world code. -/
local instance : DecidableEq Code := inferInstanceAs
  (DecidableEq (Bool × Bool × Option Bool × Option Bool × Bool))

/-- Compare the two raw tables and both coordinate bijections literally. -/
private def coordinates (x y : S.Raw × B) : Procedure (Steps.Move x y) where
  condition f := x.1 = y.1 ∧ ⇑f.left = id ∧ ⇑f.right = id
  test f := decide (key x.1 = key y.1) &&
    ((OnePoint.input two).same (OnePoint.input two) f.left id &&
     (OnePoint.input two).same (OnePoint.input two) f.right id)
  correct f := by
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_iff,key_injective.eq_iff,
      Inventory.same_iff,Inventory.same_iff]

/-- A Boolean observation is required to be true. -/
private def bit {A : Type} (f : A → Bool) : Procedure A :=
  ⟨fun x => f x = true,f,fun _ => Iff.rfl⟩

/-- Act on the actual two-element set of witness names. -/
private def act {x y : B} (i : x ⟶ y) : Bool ≃ Bool := i

/-- The admissibility policy requires a bit of the choices. In both tests
the chosen correspondence must carry the second bit and fix the first. -/
private def policy (pick : Bool × Bool → Bool) : S.Admission B where
  extra := bit fun x => pick x.2.value
  compare x y := {
    comparison := coordinates x y
    parameter := ⟨fun _ => x.2.value.1 = y.2.value.1,
      fun _ => decide (x.2.value.1 = y.2.value.1),fun _ => decide_eq_true_iff⟩
    witness := ⟨fun f => (act f.aux) x.2.value.2 = y.2.value.2,
      fun f => decide ((act f.aux) x.2.value.2 = y.2.value.2),
      fun _ => decide_eq_true_iff⟩ }

/-- Every world in this theory is lawful even though a proposed step may
fail to preserve its source relation or domain. -/
private theorem identity_transports (i : Discrete Bool) (a : World (OnePoint.frame Bool)) :
    labels.transports (𝟙 i) a a id := by
  let z : labels.Node := ⟨i,a,fun n => nomatch n⟩
  have e := (Node.bijection_transports (Node.identity z) (𝟙 i) rfl).1
  change labels.transports (𝟙 i) a a (Node.forward (Node.identity z)) at e
  rw [Node.forward_identity] at e
  exact e

/-- The literal-coordinate test supplies a raw structural comparison,
including on tables whose state function fails primitive preservation. -/
private theorem structural {x y : S.Raw × B} (f : Steps.Move x y)
    (e : x.1 = y.1) (l : ⇑f.left = id) (r : ⇑f.right = id) : f.structural := by
  rcases x with ⟨x,p⟩
  rcases y with ⟨y,q⟩
  change x = y at e
  subst y
  let m : Steps.Move (x,p) (x,q) := ⟨𝟙 _,Equiv.refl _,Equiv.refl _,f.aux⟩
  have eq : f = m := Steps.Move.ext (Subsingleton.elim _ _)
    (Equiv.ext (congrFun l)) (Equiv.ext (congrFun r)) rfl
  rw [eq]
  have a := identity_transports x.tag x.a
  have b := identity_transports x.tag x.b
  exact ⟨⟨a,a⟩,⟨b,b⟩,rfl⟩

/-- The independent check on the fixed parameter is comparison invariant.
All raw comparisons, including those of rejected records, are closed. -/
theorem policy_laws : (policy Prod.fst).Laws where
  refl x := ⟨structural _ rfl rfl rfl,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  trans f g hf hg := by
    obtain ⟨⟨ef,lf,rf⟩,pf,wf⟩ := hf.2
    obtain ⟨⟨eg,lg,rg⟩,pg,wg⟩ := hg.2
    have l : ⇑(f.comp g).left = id := by
      change ⇑g.left ∘ ⇑f.left = id
      rw [lf,lg]; rfl
    have r : ⇑(f.comp g).right = id := by
      change ⇑g.right ∘ ⇑f.right = id
      rw [rf,rg]; rfl
    exact ⟨structural _ (ef.trans eg) l r,⟨ef.trans eg,l,r⟩,pf.trans pg,
      (congrArg (act g.aux) wf).trans wg⟩
  symm f hf := by
    obtain ⟨⟨ef,lf,rf⟩,pf,wf⟩ := hf.2
    have l : ⇑f.reverse.left = id := funext fun z =>
      f.left.symm_apply_eq.mpr (congrFun lf z).symm
    have r : ⇑f.reverse.right = id := funext fun z =>
      f.right.symm_apply_eq.mpr (congrFun rf z).symm
    exact ⟨structural _ ef.symm l r,⟨ef.symm,l,r⟩,pf.symm,
      (act f.aux).symm_apply_eq.mpr wf.symm⟩
  invariant {x y} _ hf := by
    change S.valid x.1 ∧ x.2.value.1 = true ↔ S.valid y.1 ∧ y.2.value.1 = true
    rw [hf.2.1.1,hf.2.2.1]

/-- The same carrier identity, with the relation chosen independently
at its two endpoints, gives both legal and illegal primitive records. -/
private def raw (i a b : Bool) : S.Raw :=
  ⟨⟨i⟩,(OnePoint.world two a false false).val,(OnePoint.world two b false false).val,
    fun _ x => x⟩

/-- Empty predicates and domains admit this step at each type label. -/
private def given (i : Bool) : S.Solution :=
  ⟨raw i false false,(S.scan.correct _).mp rfl⟩

/-- Comparison on raw records can be tested independently of admissibility. -/
private def move (p q : B) (i : Bool ≃ Bool) :
    Steps.Move ((given false).raw,p) ((given false).raw,q) :=
  ⟨𝟙 _,Equiv.refl _,Equiv.refl _,i⟩

/-- Exchange the names of the two available witnesses. -/
private def swap : Bool ≃ Bool := ⟨Bool.not,Bool.not,Bool.not_not,Bool.not_not⟩

/-- No map can carry a true entry of the unary predicate to the empty one.
The raw test is sensitive to the direction before either record is qualified. -/
theorem transports_test :
    labels.transports (𝟙 (Discrete.mk false)) (raw false false false).a
        (raw false false false).b id ∧
    ¬ labels.transports (𝟙 (Discrete.mk false)) (raw false true false).a
        (raw false true false).b id := by
  refine ⟨identity_transports _ _,fun h => ?_⟩
  let a : labels.Node := ⟨⟨false⟩,OnePoint.world two true false false⟩
  let b := (given false).target
  obtain ⟨q,hq,_⟩ := Labeling.transports_hom (a := a) (d := b) h
  let d := OnePoint.input two
  let i := Interpretation.identity OnePoint.theory
  let m := (d.totalHomEquiv d i a.value b.value).symm ⟨q,hq⟩
  have e := ((d.preservation d i a.value.val b.value.val).correct m.val).mpr m.property
  exact List.cons_ne_nil Check.relation [] e

/-- A swap at just the source violates the state equation, even though
the two structural tables are unchanged by it. -/
theorem structural_test :
    (move (choices true false) (choices true true) swap).structural ∧
    ¬ ({move (choices true false) (choices true true) swap with
          left := Equiv.sigmaCongrRight fun _ => swap}).structural := by
  refine ⟨structural _ rfl rfl rfl,fun h => ?_⟩
  exact Bool.false_ne_true (congrArg Sigma.snd (congrFun h.2.2 ⟨(),false⟩)).symm

/-- The accepted parameter cannot compensate for failed relation preservation.
The same raw predicate also tests the independent parameter bit. -/
theorem qualified_test :
    (policy Prod.fst).qualified ((given false).raw,choices true false) ∧
    ¬ (policy Prod.fst).qualified (raw false true false,choices true false) ∧
    ¬ (policy Prod.fst).qualified ((given false).raw,choices false false) :=
  ⟨⟨(given false).valid,rfl⟩,fun h =>
    List.cons_ne_nil Check.relation [] ((S.scan.correct _).mpr h.1),fun h => Bool.false_ne_true h.2⟩

/-- In Part III the same raw records occur before restriction. A rejected
record has its own identity comparison, while remaining outside Q. -/
theorem raw_q_test :
    (⟨(given false).raw,choices true false⟩ : policy_laws.Record) ∈
      policy_laws.Q Steps.Admission.tableShape.outputType ∧
    ¬ (⟨raw false true false,choices true false⟩ : policy_laws.Record) ∈
      policy_laws.Q Steps.Admission.tableShape.outputType ∧
    (policy Prod.fst).joins (Steps.Move.identity (raw false true false,choices true false)) :=
  ⟨qualified_test.1,qualified_test.2.1,policy_laws.refl _⟩

/-- Only the transposition carries the first selected witness to the second.
It cannot change the prescribed independent parameter. -/
theorem joins_test :
    (policy Prod.fst).joins (move (choices true false) (choices true true) swap) ∧
    ¬ (policy Prod.fst).joins (move (choices true false) (choices true true) (Equiv.refl _)) ∧
    ¬ (policy Prod.fst).joins (move (choices true false) (choices false true) swap) :=
  ⟨⟨structural _ rfl rfl rfl,⟨rfl,rfl,rfl⟩,rfl,rfl⟩,
    fun h => Bool.false_ne_true h.2.2.2,fun h => Bool.false_ne_true h.2.2.1.symm⟩

/-- Changing only the extra bit to the transported witness breaks Q
invariance, with the same comparison procedures and groupoid operations. -/
theorem not_policy_laws : ¬ (policy Prod.snd).Laws := by
  intro h
  have e := (h.invariant (move (choices true false) (choices true true) swap)
    joins_test.1).mpr ⟨(given false).valid,rfl⟩
  exact Bool.false_ne_true e.2

/-- This table fixes the source of the record at the first type name. -/
private abbrev point := (given false).source

/-- The actual fixed fiber also contains an identification with the same
underlying model whose *name* has no allowed comparison. -/
private noncomputable def endpoint (i : Bool) :
    policy_laws.Endpoint (S.atSide .source) point :=
  endpointFiberObj _ _ (policy_laws.ofStep (given i) (choices true false) rfl)
    (Iso.refl _)

/-- An actual semantic identification is retained precisely in the
permitted type range. The other name has the very same native model. -/
theorem named_test :
    policy_laws.named (S.atSide .source) point (endpoint false) ∧
    ¬ policy_laws.named (S.atSide .source) point (endpoint true) := by
  refine ⟨⟨𝟙 _,rfl⟩,?_⟩
  rintro ⟨g,_⟩
  exact Bool.false_ne_true (Discrete.eq_of_hom g).symm

/-- The finite procedure observes the image of the first source state
under the supplied fixed identification. An empty request rejects both values. -/
private def observe (want : Option Bool) : Procedure (Conditional (S.atSide .source) point × B) :=
  ⟨fun x => some (show Bool from (Node.forward x.1.ident ⟨(),false⟩).2) = want,
    fun x => decide (some (show Bool from (Node.forward x.1.ident ⟨(),false⟩).2) = want),
    fun _ => decide_eq_true_iff⟩

/-- The native meaning reads the actual fixed isomorphism in the
total model category, with the full record and witness retained. -/
private noncomputable def evaluation (want : Option Bool) :
    policy_laws.Evaluation (S.atSide .source) point Bool where
  value z := (Total.action z.iso.hom.iso.hom ⟨(),false⟩).2
  values := {b | some b = want}
  procedure := observe want

/-- The fixed triangle and the literal-coordinate test give the
invariance of this genuinely identification-dependent evaluation. -/
theorem evaluation_sound (want : Option Bool) : (evaluation want).Sound where
  invariant {x y} f := by
    let q := policy_laws.steps.map f.fst
    have first : Node.forward q.val.2.1 = id := by
      have e := policy_laws.read_map f.fst
      exact (congrArg Equiv.toFun (congrArg Steps.Move.left e)).trans f.fst.hom.property.2.1.2.1
    have e := congrArg (fun k => Total.action k.iso.hom) (endpointFiber_hom_condition _ _ f)
    change Total.action ((Node.realize q.val.2.1).hom ≫ y.iso.hom.iso.hom) =
      Total.action x.iso.hom.iso.hom at e
    rw [Total.action_comp] at e
    change Total.action y.iso.hom.iso.hom ∘ Node.forward q.val.2.1 =
      Total.action x.iso.hom.iso.hom at e
    rw [first] at e
    exact congrArg (fun p => (p ⟨(),false⟩).2) e.symm
  correct _ _ := Iff.rfl

/-- A nonidentity identification of the same unconstrained two-state table. -/
private def switched : Node.Arrow point point :=
  ⟨𝟙 _,(fun _ => Bool.not,fun _ => Bool.not),
    ((labels.isoScan _ point.value point.value).correct _).mp rfl⟩

/-- Two fixed identifications of the very same qualified record yield
opposite evaluations, so evaluating before fixing the endpoint would fail. -/
theorem identification_test :
    let x : Conditional (S.atSide .source) point := ⟨given false,Node.identity point⟩
    let y : Conditional (S.atSide .source) point := ⟨given false,switched⟩
    (observe (some false)).test (x,choices true false) = true ∧
    (observe (some false)).test (y,choices true false) = false := ⟨rfl,rfl⟩

/-- The initial witness is free to be either of the two available values. -/
private def accepted (b : Bool) : (evaluation (some false)).Output :=
  ⟨(⟨given false,Node.identity point⟩,choices true b),rfl,rfl⟩

/-- A genuine comparison has the identity at both endpoints and the
transposition of the witness names. -/
private def exchange : accepted false ⟶ accepted true :=
  ⟨(𝟙 (accepted false).data.1,swap),
    ⟨rfl,Node.forward_identity point,Node.forward_identity (given false).target⟩,rfl,rfl⟩

/-- Reading the moving name itself would distinguish two comparable
objects. Membership is unrestricted to isolate comparison invariance. -/
private def moving : policy_laws.Evaluation (S.atSide .source) point Bool where
  value z := z.fst.obj.data.2.value.2
  values := Set.univ
  procedure := Procedure.free _

/-- Invariance is an independent requirement of Construction 8.8, even when
the Boolean membership test accepts every candidate correctly. -/
theorem moving_not_sound : ¬ moving.Sound := by
  intro h
  exact Bool.false_ne_true
    (h.invariant ((evaluation_sound (some false)).realization.map exchange).fst)

/-- Both labels occur, with the sole identity comparison at each label. -/
private def catalogue : Catalogue (Discrete Bool) where
  types := recode two ⟨Discrete.mk,Discrete.as,fun _ => rfl,fun _ => rfl⟩
  typeEq := inferInstance
  comparisons x y :=
    if h : x = y then ⟨[eqToHom h],fun _ => List.mem_singleton.mpr (Subsingleton.elim _ _)⟩
    else ⟨[],fun f => False.elim (h (Discrete.ext (Discrete.eq_of_hom f)))⟩
  equal _ _ f g := isTrue (Subsingleton.elim f g)

/-- Equality on the permitted theory components is the identity test. -/
private def theoryEquality : TheoryEquality labels :=
  ⟨fun _ _ => true,fun _ _ _ _ => iff_of_true rfl rfl⟩

/-- Begin with all four pairs of bits and all bijections of witness names. -/
private def choicesBatch : Batch B :=
  Choice.batch (product two two) (fun _ => two) (fun _ => inferInstanceAs (DecidableEq Bool))

/-- Execute the original finite traversal, with its structural rejection
blocks and no input of precomputed models, changes or solutions. -/
private def result (want : Option Bool) : Run (evaluation want).Output :=
  conditional S .source point catalogue catalogue theoryEquality choicesBatch
    (policy_laws.restrictions _ _ (observe want))

/-- The elected transposition is in the printed comparison list and acts
on the same witness in the actual evaluated solution groupoid. -/
theorem exchange_listed :
    exchange ∈ ((result (some false)).output.arrows (accepted false) (accepted true)).values ∧
    act ((evaluation_sound (some false)).realization.map exchange).fst.fst.hom.val.aux false = true :=
  ⟨((result (some false)).output.arrows _ _).complete exchange,rfl⟩

/-- The positive decision and the real solution are obtained for the
same finite input with the identity identification. -/
theorem evaluated_found :
    (result (some false)).solve.positive = true ∧
    Nonempty (evaluation_sound (some false)).permitted.FullSubcategory := by
  have z := (evaluation_sound (some false)).reading.obj (accepted false)
  exact ⟨((evaluation_sound (some false)).run_positive catalogue catalogue theoryEquality
    choicesBatch).mpr ⟨z⟩,⟨z⟩⟩

/-- The opposite outcome replays a full failure certificate and excludes
the actual conditional fiber in the specified type range. -/
theorem evaluated_absent :
    (result none).replay (result none).certificate = true ∧
    IsEmpty (evaluation_sound none).permitted.FullSubcategory := by
  have h : IsEmpty (evaluation_sound none).permitted.FullSubcategory :=
    ⟨fun z => Option.some_ne_none z.obj.snd.as.val z.obj.snd.as.property⟩
  exact ⟨((evaluation_sound none).run_replay catalogue catalogue theoryEquality choicesBatch
    (result none).certificate).mpr ⟨rfl,h⟩,h⟩

/-- Restrict the native evaluation to the permitted type names only. -/
private noncomputable def limited :=
  (policy_laws.named (S.atSide .source) point).ι ⋙ (evaluation_sound (some false)).evaluator

/-- Extending a range-only problem keeps the genuine value inside and
leaves the unlisted comparison undefined outside. -/
theorem extension_test :
    policy_laws.extendValue (S.atSide .source) point limited (endpoint false) = some false ∧
    policy_laws.extendValue (S.atSide .source) point limited (endpoint true) = none := by
  refine ⟨?_,policy_laws.extend_value_of_not_named _ _ limited _ named_test.2⟩
  rw [policy_laws.extend_value _ _ limited ⟨endpoint false,named_test.1⟩]
  change some ((Total.action (𝟙 point.obj) ⟨(),false⟩).2) = some false
  rw [Total.action_id]
  rfl

end SHIGURE.FiniteDetermination.Search.EvaluationTests
