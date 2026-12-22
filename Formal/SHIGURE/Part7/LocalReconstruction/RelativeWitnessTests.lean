import Formal.SHIGURE.Part7.LocalReconstruction.RelativeActualRecords

/-! # A chosen point on a raw output (Setting 22.4)

## Implementation notes

The two-point structure carries the swap operation. A nullary rule can
produce both its identity state map and a constant state map. Both give
raw tables with the same chosen point. Only one preserves the operation.
Keeping the source point as a witness over the actual square also separates
two comparisons which would otherwise have the same permitted endpoints.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Relative.WitnessTests

open CategoryTheory ConstrainedChanges VariableNativeRecords PrimitiveOutputRules
open Chapter2.IdempotentSwap Fields.VariableBaseExamples

/-- A source point is transported by the left side of a primitive square. -/
def points : Base unrestricted unrestricted ⥤ Type where
  obj x := (entry x).change.X.carrier ()
  map g := asHom (g.iso.hom.hom.2.left.onSort ())
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Use the inverse source comparison for contravariant transport of that point. -/
def marks : Decorations unrestricted unrestricted :=
  ((Groupoid.invEquivalence (Base unrestricted unrestricted)).inverse ⋙ points ⋙
    typeToCat).toPseudoFunctor'

/-- A named output, before testing the supplied Boolean function. -/
def marked (f : Bool → Bool) (b : Bool) : VariableNativeRecords.Raw marks :=
  record marks (entry (powerState 1 f)) (Discrete.mk b)

/-- Even between records with identical state maps, a square must carry the chosen
witness. The identity square can carry the point to itself but not to its opposite. -/
theorem witness_test :
    (∃ t : ((VariableWords.raw marks).arrows (marked id false) (marked id false)).Data,
      (((VariableWords.raw marks).arrows _ _).assemble t).iso.hom.base = 𝟙 _) ∧
    ¬ ∃ t : ((VariableWords.raw marks).arrows (marked id false) (marked id true)).Data,
      (((VariableWords.raw marks).arrows _ _).assemble t).iso.hom.base = 𝟙 _ := by
  let p := VariableWords.raw marks
  constructor
  · refine ⟨(p.arrows _ _).assemble.symm (𝟙 _), ?_⟩
    rw [Equiv.apply_symm_apply]
    rfl
  · rintro ⟨t, h⟩
    let f := (p.arrows (marked id false) (marked id true)).assemble t
    have e := Discrete.eq_of_hom (witnessComparison marks f)
    change false = (points.map (Groupoid.inv f.iso.hom.base)) true at e
    change f.iso.hom.base = 𝟙 _ at h
    rw [h] at e
    exact Bool.false_ne_true e

/-- The identity state preserves the sole primitive operation. -/
theorem accepts_identity :
    Q marks (fun _ => True) (marked id false) := by
  refine ⟨(fun n => nomatch n), (fun n => nomatch n), ⟨?_, ?_, ?_⟩, trivial⟩
  · intro op a z hz
    cases op with
    | total i =>
      cases i
      refine ⟨a, ?_, hz⟩
      intro s k
      cases k with
      | here => rfl
      | there k => exact nomatch k
    | partialOp p => exact nomatch p
    | quantity q => exact nomatch q
  · exact fun r => nomatch r
  · exact fun p => nomatch p

/-- One output sort and one rule which needs no subexpressions. -/
def shape : Shape.{0} where
  Aux := Empty
  Rule := Unit
  arity _ := 0
  input _ i := Fin.elim0 i
  result _ := none

/-- The parameter selects one of the two actual state graphs. -/
def ops : Operations shape (VariableNativeRecords.Raw marks) (fun _ => PUnit.{2}) where
  Parameter _ := ULift.{1} Bool
  domain _ := Set.univ
  interpret _ x := marked (if x.val.1.down then id else fun _ => false) false

/-- The application returns the identity exactly on the true parameter. -/
theorem domain_outputs :
    ops.interpret () ⟨(⟨true⟩, fun i => Fin.elim0 i), trivial⟩ = marked id false ∧
      ops.interpret () ⟨(⟨false⟩, fun i => Fin.elim0 i), trivial⟩ =
        marked (fun _ => false) false := ⟨rfl, rfl⟩

/-- The actual local output queries accept one raw result and reject the other. -/
theorem admission_test :
    let d := VariableWords.declaration marks ops
    let q := ops.predicates (Q marks (fun _ => True)) (fun _ => Set.univ)
    d.labels.data none (marked id false) ∈ (d.labels.view q).predicates none ∧
      d.labels.data none (marked (fun _ => false) false) ∉ (d.labels.view q).predicates none := by
  intro d q
  refine ⟨(d.labels.admissible_iff q none _).mp accepts_identity, ?_⟩
  intro h
  have bad := (d.labels.admissible_iff q none _).mpr h
  exact comparison_before_preservation.2 bad.2.2.1

/-- Evaluating the concrete nullary rule after reading its parameter yields
a defined local result in both cases. Admission then recovers precisely the
identity branch, using the actual preservation test. -/
theorem evaluated_test (b : Bool) :
    let d := VariableWords.declaration marks ops
    let q := ops.predicates (Q marks (fun _ => True)) (fun _ => Set.univ)
    let expr : RuleExpr ops.rules none := .app () ⟨b⟩ (fun i => Fin.elim0 i)
    ∃ y, RuleEvaluates ((d.labels.read q).expression expr) y ∧
      (y ∈ (d.labels.view q).predicates none ↔ b = true) := by
  intro d q expr
  let y := ops.interpret () ⟨(⟨b⟩, fun i => Fin.elim0 i), trivial⟩
  have h : RuleEvaluates expr y :=
    RuleEvaluates.app (R := ops.rules) () ⟨b⟩ (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) trivial
  refine ⟨_, (d.labels.evaluates_iff q expr y).mp h, ?_⟩
  cases b
  · exact ⟨fun bad => False.elim (admission_test.2 bad),
      fun h' => False.elim (Bool.false_ne_true h')⟩
  · exact ⟨fun _ => rfl, fun _ => admission_test.1⟩

end SHIGURE.Reconstruction.Relative.WitnessTests
