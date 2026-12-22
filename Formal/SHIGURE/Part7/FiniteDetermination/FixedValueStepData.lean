import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueAdmission
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueReduct
import Formal.SHIGURE.Part7.FiniteDetermination.FixedValueRunExample

/-! # Prescribed structures on conditional changes in Theorem 23.2

## Implementation notes

Construction 22.1 fixes the primitive entries of a subsignature as well as
the action on the designated carriers. The two endpoint tables of Definition
8.1 can use different theory labels and inclusions. Check each reduct on the
raw table and use the existing Chapter 7 tests for the actions.

The raw groupoid also contains failed tables. A comparison there must preserve
the outcome of the joint reduct test. Requiring both records to pass would
remove identities at failed records. Assuming that arbitrary comparisons
preserve prescribed structures would impose extra invariance on the input.
Agreement of the two decisions suffices and retains every comparison between
passing records.

The chosen endpoint of Construction 8.8 is a third table. Its check accompanies
the evaluation so that the independent admissibility rule applies before either
the endpoint or its identification has been chosen.
-/

universe u v w p s b c m

namespace SHIGURE.FiniteDetermination.Search

open CategoryTheory Observation Labeling Steps

variable {I : Type w} [Groupoid.{v} I] {L : Labeling.{u,v,w} I}
variable {P : Type p} [Groupoid.{s} P] {S : Steps L P}
variable {B : Type b} [Groupoid.{c} B] {H : S.Admission B}
variable {σ : I → Signature.{u}} {n : ∀ i, Subsignature (σ i) (L.theory i).signature}

namespace Steps

/-- Compare both raw endpoint tables with the structures prescribed at
their types. The state function and the auxiliary choices remain free. -/
def reducts (S : Steps L P) (r : ∀ i, FixedReduct (L.input i) (n i)) : Procedure S.Raw where
  condition x :=
    (n (S.src.obj x.tag)).val.restrict x.a.model = (r (S.src.obj x.tag)).model ∧
    (n (S.tgt.obj x.tag)).val.restrict x.b.model = (r (S.tgt.obj x.tag)).model
  test x := (r (S.src.obj x.tag)).test x.a && (r (S.tgt.obj x.tag)).test x.b
  correct x := by rw [Bool.and_eq_true, FixedReduct.test_iff, FixedReduct.test_iff]

/-- The two primitive tests decide the literal equalities of Construction
22.1 even before the ambient Laws have been checked. -/
theorem reducts_test_iff (S : Steps L P) (r : ∀ i, FixedReduct (L.input i) (n i))
    (x : S.Raw) : (S.reducts r).test x = true ↔
      (n (S.src.obj x.tag)).val.restrict x.a.model = (r (S.src.obj x.tag)).model ∧
      (n (S.tgt.obj x.tag)).val.restrict x.b.model = (r (S.tgt.obj x.tag)).model :=
  (S.reducts r).correct x

namespace Admission

variable (H : S.Admission B) (r : ∀ i, FixedReduct (L.input i) (n i))

/-- A primitive rule of Theorem 23.2 combining the original procedures with
the prescribed entries. Equality of the two Boolean results is decidable
without a decision procedure on semantic structures. -/
def withReducts : S.Admission B where
  extra := {
    condition x := H.extra.condition x ∧ (S.reducts r).condition x.1
    test x := H.extra.test x && (S.reducts r).test x.1
    correct x := by rw [Bool.and_eq_true, H.extra.correct, (S.reducts r).correct] }
  compare x y := {
    comparison := {
      condition f := (H.compare x y).comparison.condition f ∧
        ((S.reducts r).condition x.1 ↔ (S.reducts r).condition y.1)
      test f := (H.compare x y).comparison.test f &&
        decide ((S.reducts r).test x.1 = (S.reducts r).test y.1)
      correct f := by
        rw [Bool.and_eq_true, (H.compare x y).comparison.correct, decide_eq_true_iff,
          Bool.eq_iff_iff, (S.reducts r).correct, (S.reducts r).correct] }
    parameter := (H.compare x y).parameter
    witness := (H.compare x y).witness }

/-- The independent condition of Definition 8.1 keeps the two original Laws
and preservation test and adds exactly the two prescribed structures. -/
theorem with_reducts_qualified_iff (x : S.Raw × B) :
    (H.withReducts r).qualified x ↔ H.qualified x ∧ (S.reducts r).condition x.1 :=
  and_assoc.symm

/-- On every candidate the original structural scan and the executable
extra test decide the full condition, including both fixed reducts. -/
theorem with_reducts_test_iff (x : S.Raw × B) :
    (S.scan.failures x.1 = [] ∧ (H.withReducts r).extra.test x = true) ↔
      H.qualified x ∧
      (n (S.src.obj x.1.tag)).val.restrict x.1.a.model = (r (S.src.obj x.1.tag)).model ∧
      (n (S.tgt.obj x.1.tag)).val.restrict x.1.b.model = (r (S.tgt.obj x.1.tag)).model := by
  rw [S.scan.correct, (H.withReducts r).extra.correct]
  exact H.with_reducts_qualified_iff r x

/-- The comparison procedure keeps every original square whose raw
records agree on the outcome of the joint test. -/
theorem with_reducts_joins_iff {x y : S.Raw × B} (f : Move x y) :
    (H.withReducts r).joins f ↔ H.joins f ∧
      ((S.reducts r).condition x.1 ↔ (S.reducts r).condition y.1) :=
  ⟨fun h => ⟨⟨h.1, h.2.1.1, h.2.2⟩, h.2.1.2⟩,
   fun h => ⟨h.1.1, ⟨h.1.2.1, h.2⟩, h.1.2.2⟩⟩

end Admission
end Steps

namespace Labeling.Node

variable (a : L.Node) {τ : Signature.{u}} {j : Subsignature τ (L.theory a.index).signature}
variable (r : FixedReduct (L.input a.index) j) {X : Type*}

/-- Check the designated endpoint of Construction 8.8 against its own
prescription before using the given procedure on a candidate. -/
def withReduct (t : Procedure X) : Procedure X where
  condition x := r.procedure.condition a.value.val ∧ t.condition x
  test x := r.test a.value.val && t.test x
  correct x := by rw [Bool.and_eq_true, r.test_iff, r.procedure_iff, t.correct]

/-- The endpoint test uses exactly the structure of the supplied table,
independently of the evaluation and of the chosen isomorphism. -/
theorem with_reduct_iff (t : Procedure X) (x : X) :
    (a.withReduct r t).test x = true ↔
      j.val.restrict a.value.val.model = r.model ∧ t.condition x := by
  rw [(a.withReduct r t).correct]
  exact and_congr_left' (r.procedure_iff _)

end Labeling.Node

namespace ValueNames

variable (d : ValueNames.{u,v,w,m} L) (r : ∀ i, FixedReduct (L.input i) (n i))

/-- The Chapter 7 state requirement and the two fixed structures are
independent tests on the original primitive records. -/
theorem reducts_qualified_iff (H : S.Admission B) (x : S.Raw × B) :
    (d.restrict (H.withReducts r)).qualified x ↔
      (d.restrict H).qualified x ∧ (S.reducts r).condition x.1 := by
  rw [d.qualified_iff, d.qualified_iff, H.with_reducts_qualified_iff, and_right_comm]

/-- Both directions of the Chapter 7 equations remain in force on
each endpoint isomorphism, including on unchecked records. -/
theorem reducts_joins_iff (H : S.Admission B) {x y : S.Raw × B} (f : Move x y) :
    (d.restrict (H.withReducts r)).joins f ↔ (d.restrict H).joins f ∧
      ((S.reducts r).condition x.1 ↔ (S.reducts r).condition y.1) := by
  rw [d.joins_iff, d.joins_iff, H.with_reducts_joins_iff, and_right_comm]

/-- Definition 8.1, including invariance on the entire raw groupoid. The
original laws are needed only after imposing the fixed state equations. -/
theorem reducts_laws (h : (d.restrict H).Laws) : (d.restrict (H.withReducts r)).Laws where
  refl x := (d.reducts_joins_iff r H _).mpr ⟨h.refl x, Iff.rfl⟩
  trans f g hf hg := by
    obtain ⟨hf, ex⟩ := (d.reducts_joins_iff r H f).mp hf
    obtain ⟨hg, ey⟩ := (d.reducts_joins_iff r H g).mp hg
    exact (d.reducts_joins_iff r H _).mpr ⟨h.trans f g hf hg, ex.trans ey⟩
  symm f hf := by
    obtain ⟨hf, e⟩ := (d.reducts_joins_iff r H f).mp hf
    exact (d.reducts_joins_iff r H _).mpr ⟨h.symm f hf, e.symm⟩
  invariant f hf := by
    obtain ⟨hf, e⟩ := (d.reducts_joins_iff r H f).mp hf
    rw [d.reducts_qualified_iff, d.reducts_qualified_iff]
    exact and_congr (h.invariant f hf) e

/-- Every original comparison between qualifying records survives,
with its complete type label, both state bijections and all choices. -/
theorem reducts_joins_of_qualified (H : S.Admission B) {x y : S.Raw × B}
    (hx : (d.restrict (H.withReducts r)).qualified x)
    (hy : (d.restrict (H.withReducts r)).qualified y) (f : Move x y) :
    (d.restrict (H.withReducts r)).joins f ↔ (d.restrict H).joins f := by
  rw [d.reducts_joins_iff]
  exact and_iff_left (iff_of_true ((d.reducts_qualified_iff r H x).mp hx).2
    ((d.reducts_qualified_iff r H y).mp hy).2)

section Tables

variable (h : (d.restrict (H.withReducts r)).Laws) {side : Side} {a : L.Node}
variable {t : Procedure (Conditional (S.atSide side) a × B)}

/-- Both actual endpoints of the recovered change carry the prescribed
entries, whichever endpoint is identified with the fixed input. -/
theorem step_reduct (x : d.Output h side a t) (k : Side) :
    let z := (S.atSide k).obj x.data.1.step
    (n z.index).val.restrict z.value.val.model = (r z.index).model := by
  have hx := ((d.reducts_qualified_iff r H (x.data.1.step.raw, x.data.2)).mp
    ⟨x.data.1.step.valid, x.valid.1⟩).2
  cases k
  · exact hx.1
  · exact hx.2

/-- Extract the actual source or target as a successful fixed table of
Theorem 23.2. This computation retains every auxiliary entry of the node. -/
def stepTable (x : d.Output h side a t) (k : Side) :
    (r ((S.atSide k).obj x.data.1.step).index).Accepted :=
  let z := (S.atSide k).obj x.data.1.step
  ⟨z.value.val, z.value.property, d.step_reduct r h x k⟩

/-- The extracted table is enumerated by the fixed-model search. Its
native model is literally the corresponding endpoint in the total category. -/
theorem step_table_native (x : d.Output h side a t) (k : Side) :
    let z := (S.atSide k).obj x.data.1.step
    let y := d.stepTable r h x k
    y ∈ (r z.index).enumerate.values ∧ (r z.index).lawful y = z.value ∧
      TotalModel.ofModel _ ((r z.index).native y).model = z.obj := by
  refine ⟨(r _).enumerate.complete _, rfl, ?_⟩
  rw [FixedReduct.native_model]
  rfl

/-- The fixed endpoint of the first pullback also yields an accepted table.
This uses its own test and requires no transport assumption on the reducts. -/
def fixedTable (x : d.Output h side a (a.withReduct (r a.index) t)) :
    (r a.index).Accepted :=
  ⟨a.value.val, a.value.property, ((r a.index).procedure_iff _).mp x.valid.2.2.1⟩

/-- The model recovered from the third table is the original fixed
endpoint itself, including the precise assignment used by the search. -/
theorem fixed_table_native (x : d.Output h side a (a.withReduct (r a.index) t)) :
    let y := d.fixedTable r h x
    y ∈ (r a.index).enumerate.values ∧ (r a.index).lawful y = a.value ∧
      TotalModel.ofModel _ ((r a.index).native y).model = a.obj := by
  refine ⟨(r _).enumerate.complete _, rfl, ?_⟩
  rw [FixedReduct.native_model]
  rfl

end Tables

variable (h : (d.restrict H).Laws) (side : Side) (a : L.Node)
variable (t : Procedure (Conditional (S.atSide side) a × B))
variable (J : Catalogue I) (C : Catalogue P) (eq : TheoryEquality L) (witnesses : Batch B)

/-- Theorem 23.2 on whole output records. The search with prescribed
structures returns precisely the original changes, identifications and
choices passing the same table checks at the two ends and at the fixed input. -/
theorem run_reducts_iff (x : Conditional (S.atSide side) a × B) :
    (∃ y ∈ (d.run (d.reducts_laws r h) side a (a.withReduct (r a.index) t)
        J C eq witnesses).output.objects.values, y.data = x) ↔
      (∃ y ∈ (d.run h side a t J C eq witnesses).output.objects.values, y.data = x) ∧
      (S.reducts r).test x.1.step.raw = true ∧ (r a.index).test a.value.val = true := by
  rw [(S.reducts r).correct, (r a.index).test_iff, ← (r a.index).procedure_iff]
  constructor
  · rintro ⟨y, _, rfl⟩
    obtain ⟨hy, hr⟩ := (d.reducts_qualified_iff r H (y.data.1.step.raw, y.data.2)).mp
      ⟨y.data.1.step.valid, y.valid.1⟩
    let z : d.Output h side a t := ⟨y.data, hy.2, y.valid.2.1, y.valid.2.2.2⟩
    exact ⟨⟨z, (d.run h side a t J C eq witnesses).output.objects.complete _, rfl⟩,
      hr, y.valid.2.2.1⟩
  · rintro ⟨⟨z, _, rfl⟩, hr, ha⟩
    have hy := (d.reducts_qualified_iff r H (z.data.1.step.raw, z.data.2)).mpr
      ⟨⟨z.data.1.step.valid, z.valid.1⟩, hr⟩
    let y : d.Output (d.reducts_laws r h) side a (a.withReduct (r a.index) t) :=
      ⟨z.data, hy.2, z.valid.2.1, ha, z.valid.2.2⟩
    exact ⟨y, (d.run (d.reducts_laws r h) side a (a.withReduct (r a.index) t)
      J C eq witnesses).output.objects.complete _, rfl⟩

end ValueNames

namespace FixedValueExample

/-- The entire expanded signature of the two-point example, with the
selected value false and the full unary relation, is prescribed. -/
private def stepData (i : Discrete Unit) :
    FixedReduct (labels.input i) Reconstruction.GraphExamples.names := prescribed true

/-- Vary a single relation entry while keeping the chosen witness false.
The remaining entry still satisfies the existential Law of Theorem 22.2. -/
private def varied (full : Bool) : World input.frame :=
  { world false with relation := fun _ x => full || !x.head }

/-- An actual one-way change into the full relation. Both source choices
preserve the marked value and use the same fixed target identification. -/
private def intoFull (full : Bool) :
    Conditional (step.atSide .target) (point false) × Discrete Unit :=
  let x : step.Raw := ⟨⟨()⟩, varied full, world false, fun _ => id⟩
  (⟨⟨x, (step.scan.correct x).mp (by cases full <;> rfl)⟩, 𝟙 (point false)⟩, ⟨()⟩)

/-- The raw test checks the target independently of the source. The fixed
input is tested on its own entries even under unrestricted evaluation. -/
theorem step_data_tests :
    let x := (intoFull true).1.step.raw
    (step.reducts stepData).test x = true ∧
    (step.reducts stepData).test { x with b := varied false } = false ∧
    ((point false).withReduct (prescribed true) (Procedure.free Unit)).test () = true ∧
    ((point true).withReduct (prescribed true) (Procedure.free Unit)).test () = false :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Both changes occur in the original run of Theorem 23.2. Prescribing
the structure removes precisely the one with a missing source relation
entry, although both changes already act identically on the fixed sort. -/
theorem step_data_run (J : Catalogue (Discrete Unit)) (eq : TheoryEquality labels)
    (w : Batch (Discrete Unit)) (full : Bool) :
    let a := point false
    let t := Procedure.free (Conditional (step.atSide .target) a × Discrete Unit)
    (∃ x ∈ (fixed.run policy_laws .target a t J J eq w).output.objects.values,
      x.data = intoFull full) ∧
    ((∃ x ∈ (fixed.run (fixed.reducts_laws stepData policy_laws) .target a
        (a.withReduct (prescribed true) t) J J eq w).output.objects.values,
      x.data = intoFull full) ↔ full = true) := by
  let a := point false
  let t := Procedure.free (Conditional (step.atSide .target) a × Discrete Unit)
  let z : fixed.Output policy_laws .target a t :=
    ⟨intoFull full, (extra_iff _).mpr ⟨rfl, rfl⟩, fixed.preserves_id a, True.intro⟩
  have found : ∃ x ∈ (fixed.run policy_laws .target a t J J eq w).output.objects.values,
      x.data = intoFull full :=
    ⟨z, (fixed.run policy_laws .target a t J J eq w).output.objects.complete _, rfl⟩
  refine ⟨found, (fixed.run_reducts_iff stepData policy_laws .target a t J J eq w
    (intoFull full)).trans ?_⟩
  rw [and_iff_right found, and_iff_left (show (stepData a.index).test a.value.val = true by rfl)]
  cases full <;> rfl

end FixedValueExample

end SHIGURE.FiniteDetermination.Search
