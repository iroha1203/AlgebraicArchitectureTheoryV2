import Formal.SHIGURE.Part7.LocalReconstruction.GeometryPointGraphs
import Mathlib.Data.List.Forall2

/-! # Detector inputs from point graphs (Example 22.2b)

The Atom, object and law entries of one local comparison determine how an
observation is read at the target. This applies to every signed list in
either comparison mode, including probes absent from the input annotations.

## Implementation notes

Use `List.Forall₂` to check the Atom edges at each position. Passing to a set
of Atoms would discard the order and repeated occurrences used by an exact
detector. Query constructors distinguish relation from identification even
when both use the same Atom pair. Only the Atom component needs an inverse.
The object and law entries select the target configuration and detector.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.LocalRecord

open CategoryTheory Circuit

variable {L : Type u} {m : Mode} {glue : Bool} {X Y : LocalRecord.{u,v} m glue L}

/-- For the input reconstruction in Example 22.2b, lifting the graph of a
single signed query along the list gives exactly the graph of `Circuit.move`. -/
private theorem forall₂_move_iff {A B : Type u} (e : A ≃ B)
    (R : Query A × Bool → Query B × Bool → Prop) (d : Datum A) (d' : Datum B)
    (h : ∀ p r, R p r ↔ (p.1.transport e, p.2) = r) :
    List.Forall₂ R d d' ↔ Circuit.move e d = d' := by
  have hr : R = fun p r => (p.1.transport e, p.2) = r :=
    funext fun p => funext fun r => propext (h p r)
  rw [hr, ← List.forall₂_map_left_iff (R := Eq)
    (f := fun p : Query A × Bool => (p.1.transport e, p.2)), List.forall₂_eq_eq_eq]
  rfl

/-- Example 22.2b recovers the whole detector input from the forward Atom
slots of `pointGraph`. Every candidate list is tested, including the empty list. -/
theorem point_datum_iff (f : X ⟶ Y) (d : Datum X.realize.names.Atom)
    (d' : Datum Y.realize.names.Atom) :
    List.Forall₂ (fun p r => (match p.1, r.1 with
      | .member a, .member b => (pointGraph f).graph () (.atom a) (.atom b)
      | .related a c, .related b s | .identified a c, .identified b s =>
        (pointGraph f).graph () (.atom a) (.atom b) ∧
          (pointGraph f).graph () (.atom c) (.atom s)
      | _, _ => False) ∧ p.2 = r.2) d d' ↔
    Circuit.move ((assembly m glue L).map f).val.base.atom d = d' := by
  apply forall₂_move_iff
  rintro ⟨q, b⟩ ⟨r, c⟩
  rw [Prod.mk.injEq]
  refine and_congr ?_ Iff.rfl
  let e := ((assembly m glue L).map f).val.base.atom
  have ha : ∀ x y, (pointGraph f).graph () (.atom x) (.atom y) ↔ e x = y :=
    fun x y => (point_slot f (.atom x) (.atom y)).trans ⟨Point.atom.inj, congrArg Point.atom⟩
  cases q with
  | member a =>
    change _ ↔ Query.member (e a) = r
    cases r <;> simp only [ha, Query.member.injEq, reduceCtorEq]
  | related a x =>
    change _ ↔ Query.related (e a) (e x) = r
    cases r <;> simp only [ha, Query.related.injEq, reduceCtorEq]
  | identified a x =>
    change _ ↔ Query.identified (e a) (e x) = r
    cases r <;> simp only [ha, Query.identified.injEq, reduceCtorEq]

variable {f : X ⟶ Y} {d : Datum X.realize.names.Atom} {d' : Datum Y.realize.names.Atom}
  (hd : List.Forall₂ (fun p r => (match p.1, r.1 with
    | .member a, .member b => (pointGraph f).graph () (.atom a) (.atom b)
    | .related a c, .related b s | .identified a c, .identified b s =>
      (pointGraph f).graph () (.atom a) (.atom b) ∧
        (pointGraph f).graph () (.atom c) (.atom s)
    | _, _ => False) ∧ p.2 = r.2) d d')

include hd

/-- Recover the original signed input of Example 22.2b using the inverse Atom
map alone, even when the local comparison has no inverse. -/
theorem point_datum_symm :
    Circuit.move ((assembly m glue L).map f).val.base.atom.symm d' = d := by
  rw [← (point_datum_iff f d d').mp hd]
  exact Circuit.move_symm _ _

/-- An annotated input edge in Example 22.2b carries the same probe as the
individual Atom edges. This uses only forward preservation of annotations. -/
theorem point_sample {i : X.realize.names.law.Index} {j : Y.realize.names.law.Index}
    {x : X.realize.names.law.Input i} {y : Y.realize.names.law.Input j}
    (hx : (pointGraph f).graph () (.input i x) (.input j y))
    (hs : X.realize.data.sensors.sample i x = some d) :
    Y.realize.data.sensors.sample j y = some d' := by
  obtain ⟨rfl, hy⟩ := Point.input.inj ((point_slot f _ _).mp hx)
  rw [← eq_of_heq hy, ← (point_datum_iff f d d').mp hd]
  exact ((assembly m glue L).map f).property.sensors.sample i x d hs

/-- The object edge of Example 22.2b transports the configuration against
which a recovered list is tested, preserving both signs of each query. -/
theorem point_matches_iff {o : X.realize.names.Object} {p : Y.realize.names.Object}
    (ho : (pointGraph f).graph () (.object o) (.object p)) :
    Matches d' (Y.realize.data.operations.formation.config p) ↔
      Matches d (X.realize.data.operations.formation.config o) := by
  let a : X.realize ⟶ Y.realize := (assembly m glue L).map f
  rw [← Point.object.inj ((point_slot f _ _).mp ho), ← a.property.base.config,
    ← (point_datum_iff f d d').mp hd]
  exact Circuit.matches_iff _ _ _

/-- The law edge in Example 22.2b selects the corresponding detector.
Its answer on a recovered probe is independent of any configuration match. -/
theorem point_answers_iff {i : X.realize.names.law.Index} {j : Y.realize.names.law.Index}
    (hi : (pointGraph f).graph () (.law i) (.law j)) :
    Y.realize.data.sensors.answers j (Y.realize.data.equations.detector j) d' ↔
      X.realize.data.sensors.answers i (X.realize.data.equations.detector i) d := by
  let a : X.realize ⟶ Y.realize := (assembly m glue L).map f
  rw [← Point.law.inj ((point_slot f _ _).mp hi), ← a.property.law.detector,
    ← (point_datum_iff f d d').mp hd]
  exact a.property.sensors.answers_iff X.realize.valid.sensors Y.realize.valid.sensors i _ d

/-- Example 22.2b reconstructs a matching accepted observation from one
comparison graph even when its object or law map identifies distinct names. -/
theorem point_observation_iff {o : X.realize.names.Object} {p : Y.realize.names.Object}
    {i : X.realize.names.law.Index} {j : Y.realize.names.law.Index}
    (ho : (pointGraph f).graph () (.object o) (.object p))
    (hi : (pointGraph f).graph () (.law i) (.law j)) :
    (Matches d' (Y.realize.data.operations.formation.config p) ∧
      Y.realize.data.sensors.answers j (Y.realize.data.equations.detector j) d') ↔
    Matches d (X.realize.data.operations.formation.config o) ∧
      X.realize.data.sensors.answers i (X.realize.data.equations.detector i) d := by
  rw [← Point.object.inj ((point_slot f _ _).mp ho),
    ← Point.law.inj ((point_slot f _ _).mp hi), ← (point_datum_iff f d d').mp hd]
  exact ((assembly m glue L).map f).property.observation_iff o i d

end SHIGURE.Reconstruction.Geometry.LocalRecord
