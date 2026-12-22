import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueActions
import Formal.SHIGURE.Part7.FiniteDetermination.EnumerationEvaluationRange

/-! # Conditional changes fixing observation and parameter values (Theorem 23.2)

## Implementation notes

Chapter 7 requires the identity on fixed value sorts for the change, the two
isomorphisms of a comparison and the chosen identification. We intersect the
raw tests of Definition 8.1 with the first two requirements before imposing its
groupoid and invariance hypotheses. An independent policy need not be invariant
under permutations of the fixed values.

In the first pullback of Construction 8.8 the permitted type names and both
actions of the actual identification define a full subgroupoid. The finite
procedure checks this identification before calling the original evaluation.
An extra condition on an unmarked change could not distinguish two different
identifications of that change. Using the full subgroupoid directly also keeps
the given value functor and allowed subset, including when all values are allowed.
-/

universe u v w r s b c n e

namespace SHIGURE.FiniteDetermination.Search.ValueNames

open CategoryTheory CategoryTheory.Limits Observation Labeling ConstrainedChanges Steps

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type r} [Groupoid.{s} P] {S : Steps L P}
variable {B : Type b} [Groupoid.{c} B] {H : S.Admission B}
variable (d : ValueNames.{u,v,w,n} L)

/-- Chapter 7 on raw tables. The one-way state map and both directions of
each comparison are tested independently of the supplied policy. -/
def restrict (H : S.Admission B) : S.Admission B where
  extra := {
    condition x := d.Keeps (S.src.obj x.1.tag) (S.tgt.obj x.1.tag)
      ((S.left x.1.tag).act (S.right x.1.tag) (S.word x.1.tag) x.1.state) ∧ H.extra.condition x
    test x := d.test (S.src.obj x.1.tag) (S.tgt.obj x.1.tag)
      ((S.left x.1.tag).act (S.right x.1.tag) (S.word x.1.tag) x.1.state) && H.extra.test x
    correct x := by rw [Bool.and_eq_true, test_iff, H.extra.correct] }
  compare x y := {
    comparison := {
      condition f :=
        (d.Keeps (S.src.obj x.1.tag) (S.src.obj y.1.tag) f.left ∧
          d.Keeps (S.src.obj y.1.tag) (S.src.obj x.1.tag) f.left.symm) ∧
        (d.Keeps (S.tgt.obj x.1.tag) (S.tgt.obj y.1.tag) f.right ∧
          d.Keeps (S.tgt.obj y.1.tag) (S.tgt.obj x.1.tag) f.right.symm) ∧
        (H.compare x y).comparison.condition f
      test f :=
        (d.test (S.src.obj x.1.tag) (S.src.obj y.1.tag) f.left &&
          d.test (S.src.obj y.1.tag) (S.src.obj x.1.tag) f.left.symm) &&
        ((d.test (S.tgt.obj x.1.tag) (S.tgt.obj y.1.tag) f.right &&
          d.test (S.tgt.obj y.1.tag) (S.tgt.obj x.1.tag) f.right.symm) &&
          (H.compare x y).comparison.test f)
      correct f := by rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, test_iff, test_iff, test_iff, test_iff, (H.compare x y).comparison.correct] }
    parameter := (H.compare x y).parameter
    witness := (H.compare x y).witness }

/-- The raw admissibility filter adds precisely the fixed component equation
to the original independent predicate, including on unlawful assignments. -/
theorem qualified_iff (H : S.Admission B) (x : S.Raw × B) :
    (d.restrict H).qualified x ↔ H.qualified x ∧
      d.Keeps (S.src.obj x.1.tag) (S.tgt.obj x.1.tag)
        ((S.left x.1.tag).act (S.right x.1.tag) (S.word x.1.tag) x.1.state) :=
  ⟨fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2⟩⟩

/-- The comparison still tests the entire original square and all choices.
The two pairs of equations concern the raw bijections at the two ends. -/
theorem joins_iff (H : S.Admission B) {x y : S.Raw × B} (f : Move x y) :
    (d.restrict H).joins f ↔ H.joins f ∧
      (d.Keeps (S.src.obj x.1.tag) (S.src.obj y.1.tag) f.left ∧
        d.Keeps (S.src.obj y.1.tag) (S.src.obj x.1.tag) f.left.symm) ∧
      (d.Keeps (S.tgt.obj x.1.tag) (S.tgt.obj y.1.tag) f.right ∧
        d.Keeps (S.tgt.obj y.1.tag) (S.tgt.obj x.1.tag) f.right.symm) :=
  ⟨fun h => ⟨⟨h.1,h.2.1.2.2,h.2.2⟩,h.2.1.1,h.2.1.2.1⟩,
   fun h => ⟨h.1.1,⟨h.2.1,h.2.2,h.1.2.1⟩,h.1.2.2⟩⟩

variable (h : (d.restrict H).Laws) (side : Side) (a : L.Node)

/-- Read the prescribed action of an admissible change on the actual model. -/
theorem keeps_step (x : h.Adm) :
    d.Keeps (h.step x).source.index (h.step x).target.index
      (Total.action (h.step x).hom) := x.property.2.1

/-- Both structural isomorphisms of an original admissible square preserve
fixed values in both directions, with no hypothesis on other comparisons. -/
theorem preserves_map {x y : h.Adm} (f : x ⟶ y) :
    d.Preserves ((h.steps ⋙ S.atSide side).map f) := by
  have hf := f.hom.property
  rw [← h.read_map f] at hf
  cases side
  · exact ((d.joins_iff H _).mp hf).2.1
  · exact ((d.joins_iff H _).mp hf).2.2

/-- The original first pullback in the specified theory range with the
Chapter 7 identity equations on the actual identification and its inverse. -/
def endpoint : ObjectProperty (h.Endpoint (S.atSide side) a) := fun z =>
  h.named (S.atSide side) a z ∧
    d.Keeps ((S.atSide side).obj (h.step z.fst)).index a.index
      (Total.action z.iso.hom.iso.hom) ∧
    d.Keeps a.index ((S.atSide side).obj (h.step z.fst)).index
      (Total.action z.iso.hom.iso.inv)

/-- On a table, only the fixed-value equations remain to be checked since
the interpretation of the chosen comparison already has a permitted name. -/
theorem endpoint_obj_iff (x : Conditional (h.steps ⋙ S.atSide side) a) :
    d.endpoint h side a x.obj ↔ d.Preserves x.ident :=
  ⟨fun hx => hx.2, fun hx => ⟨(h.named_iff _ _ _).mpr ⟨x,rfl⟩,hx⟩⟩

/-- An arbitrary allowed identification has a finite presentation retaining
its entire isomorphism and admissible record. -/
theorem endpoint_iff (z : h.Endpoint (S.atSide side) a) :
    d.endpoint h side a z ↔
      ∃ x : Conditional (h.steps ⋙ S.atSide side) a, d.Preserves x.ident ∧ x.obj = z := by
  constructor
  · intro hz
    obtain ⟨x,rfl⟩ := (h.named_iff _ _ _).mp hz.1
    exact ⟨x,(d.endpoint_obj_iff h side a x).mp hz,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (d.endpoint_obj_iff h side a x).mpr hx

/-- The fixed triangle transports the identity requirement along every
original comparison. Thus the full subgroupoid is closed under isomorphism. -/
theorem endpoint_of_hom {x y : h.Endpoint (S.atSide side) a} (f : x ⟶ y)
    (hy : d.endpoint h side a y) : d.endpoint h side a x := by
  let p := (h.steps ⋙ S.atSide side).map f.fst
  have hp : d.Preserves p := d.preserves_map h side f.fst
  have eq := congrArg (fun k => k.iso) (endpointFiber_hom_condition _ _ f)
  change Node.realize p ≪≫ y.iso.hom.iso = x.iso.hom.iso at eq
  refine ⟨h.named_of_hom _ _ f hy.1,?_⟩
  rw [← eq, Iso.trans_hom, Iso.trans_inv, Total.action_comp, Total.action_comp]
  exact ⟨d.keeps_comp hp.1 hy.2.1, d.keeps_comp hy.2.2 hp.2⟩

variable (t : Procedure (Conditional (S.atSide side) a × B))

/-- Check the selected isomorphism before the independent membership test
in (8.1). The original procedure sees both the change and its identification. -/
def condition : Procedure (Conditional (S.atSide side) a × B) where
  condition x := d.Preserves x.1.ident ∧ t.condition x
  test x := d.check x.1.ident && t.test x
  correct x := by rw [Bool.and_eq_true, check_iff, t.correct]

omit [Groupoid B] in
/-- Even an unrestricted value procedure cannot accept an identification
whose forward or backward table violates a prescribed value. -/
theorem condition_iff (x : Conditional (S.atSide side) a × B) :
    (d.condition side a t).test x = true ↔ d.Preserves x.1.ident ∧ t.condition x :=
  (d.condition side a t).correct x

/-- Lift an independently qualified table and its checked identification
into the original first pullback, before imposing any evaluation. -/
noncomputable def marked (x : Conditional (S.atSide side) a × B)
    (hx : (d.restrict H).extra.condition (x.1.step.raw,x.2))
    (hi : d.Preserves x.1.ident) : (d.endpoint h side a).FullSubcategory :=
  ⟨(h.marked _ _ x hx).obj,(d.endpoint_obj_iff h side a _).mpr hi⟩

/-- The finite objects and comparisons after all the Chapter 7 tests. -/
abbrev Output := (h.restrictions (S.atSide side) a (d.condition side a t)).Record

/-- Record the state, independent admissibility, fixed identification and
value tests separately, even when several of them fail on the same entry. -/
def logScan :
    Scan (h.restrictions (S.atSide side) a (d.condition side a t)).objects.valid :=
  let state : Scan (fun x : S.Raw × B =>
      d.Keeps (S.src.obj x.1.tag) (S.tgt.obj x.1.tag)
        ((S.left x.1.tag).act (S.right x.1.tag) (S.word x.1.tag) x.1.state)) :=
    Scan.test .state (fun x => d.test (S.src.obj x.1.tag) (S.tgt.obj x.1.tag)
      ((S.left x.1.tag).act (S.right x.1.tag) (S.word x.1.tag) x.1.state))
      (fun _ => d.test_iff _ _ _)
  let ident : Scan (fun x : Conditional (S.atSide side) a × B => d.Preserves x.1.ident) :=
    Scan.test .fixedState (fun x => d.check x.1.ident) (fun _ => d.check_iff _)
  ((state.both (H.extra.scan .admissible)).onInput
      (fun x : Conditional (S.atSide side) a × B => (x.1.step.raw,x.2))).both
    (ident.both (t.scan .evaluation))

/-- A log with finer tags still rejects every row exactly when no record exists. -/
private theorem log_valid {A : Type u} [Groupoid.{v} A] (D : Restrictions A B)
    (s : Scan D.objects.valid) (e : Enumeration (A × B)) :
    (s.log e).all (fun row => !row.isEmpty) = true ↔ IsEmpty D.Record := by
  have h := s.replay_log e
  change (decide (s.log e = s.log e) && (s.log e).all (fun row => !row.isEmpty)) = true ↔ _ at h
  rw [Bool.and_eq_true, decide_eq_true_iff, and_iff_right rfl] at h
  exact h.trans ⟨fun hn => ⟨fun x => hn ⟨x.data,x.valid⟩⟩,
    fun hn ⟨x,hx⟩ => hn.false ⟨x,hx⟩⟩

/-- The executable source or target algorithm uses the original catalogues,
raw procedures and choices. No semantic value function enters the computation. -/
def run (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L) (witnesses : Batch B) :
    Run (d.Output h side a t) :=
  let F := S.atSide side
  let changes := S.enumerate C
  let fixed := Conditional.enumerate F a J changes
  let D := h.restrictions F a (d.condition side a t)
  let tests := d.logScan h side a t
  { output := ⟨D.enumerate fixed witnesses.objects,
      D.arrows (Conditional.arrows eq (Steps.Solution.arrows J C)) witnesses.arrows⟩
    prefixLog := S.scan.log (S.candidates C) ::
      changes.values.flatMap (fun x => isoLogs J (F.obj x) a)
    finalLog := tests.log (product fixed witnesses.objects)
    correct := log_valid D tests _ }

/-- Refining the log retains exactly the objects and comparisons of the original
conditional algorithm with the fixed state and identification checks. -/
theorem run_output (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L)
    (witnesses : Batch B) :
    (d.run h side a t J C eq witnesses).output =
      (conditional S side a J C eq witnesses
        (h.restrictions (S.atSide side) a (d.condition side a t))).output := rfl

end SHIGURE.FiniteDetermination.Search.ValueNames
