import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefinedExamples

/-! # Testing context extensions and intersection flags (Example 22.2b)

## Implementation notes

We keep the one context name, three minimal fields, all actions,
observables and the entire intersection operation fixed while changing
only the selected point of a Boolean extension. The two-patch example
then uses context names distinguished solely by extension points.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.Extensions

open Overlap

/-- Change just the chosen extension value. -/
def atPoint (m : Mode) (b : Bool) : Entries (names ℤ) :=
  { (exampleRecord m ℤ).data with extension := fun _ => ⟨Bool, b⟩ }

/-- Every choice of point is independent of the other primitive equations. -/
theorem lawful (m : Mode) (b : Bool) : (atPoint m b).Valid true :=
  { (exampleRecord m ℤ).valid with sound := (exampleRecord m ℤ).valid.sound }

/-- One extension query distinguishes the two cases, despite identical minimal data. -/
theorem changed (m : Mode) :
    ((atPoint m false).fields ()).answer (.extension Bool false) ∧
      ¬ ((atPoint m true).fields ()).answer (.extension Bool false) := by
  refine ⟨rfl, fun h => ?_⟩
  change Selection.mk Bool false = Selection.mk Bool true at h
  exact Bool.false_ne_true (eq_of_heq (Selection.mk.inj h).2)

/-- Agreement of all three predicate families does not imply agreement of the fields. -/
theorem differs (m : Mode) :
    (atPoint m false).realization = (atPoint m true).realization ∧
      (atPoint m false).fields () ≠ (atPoint m true).fields () :=
  ⟨rfl, fun h => (changed m).2 ((ContextFields.eq_iff _ _).mp h _ |>.mp (changed m).1)⟩

/-- Reuse the operation at every triple, leaving both proof directions intact. -/
def variant (m : Mode) (b : Bool) : Refined m true Unit :=
  ⟨⟨names ℤ, atPoint m b, lawful m b⟩, (refinedRecord m ℤ).rule, (refinedRecord m ℤ).valid⟩

/-- The actual six-layer tables, with the same names and intersections, are distinct. -/
theorem separates (m : Mode) :
    (Refined.rows m true Unit).assemble.symm (variant m false) ≠
      (Refined.rows m true Unit).assemble.symm (variant m true) := by
  intro h
  have e := congrArg Refined.basic ((Refined.rows m true Unit).assemble.symm.injective h)
  have he : atPoint m false = atPoint m true := eq_of_heq (Record.mk.inj e).2
  exact (differs m).2 (congrArg (fun a => a.fields ()) he)

/-- The field table for the true extension passes. Changing only the extension
point or reporting all candidates as equal fails on the same triple. -/
theorem probe_pair (m : Mode) :
    let v := (atPoint m true).fields
    let r := (refinedRecord m ℤ).rule
    let p := Probes.read v r
    p.Valid v r ∧
      ¬ Probes.Valid { p with field := fun _ => ((atPoint m false).fields ()).answer } v r ∧
      ¬ Probes.Valid { p with flag := fun _ _ => true } v r := by
  intro v r p
  refine ⟨Probes.valid_read _ _, ?_, ?_⟩
  · intro h
    exact (changed m).2 ((h.points ((), (), ()) (.extension Bool false)).mp (changed m).1)
  · intro h
    exact (differs m).2 ((h.context_iff ((), (), ()) ((atPoint m false).fields ())).mp rfl).symm

/-- An unsupported rejection of the actual result also fails the tests. -/
theorem false_rejection (m : Mode) :
    let v := (atPoint m true).fields
    let r := (refinedRecord m ℤ).rule
    ¬ Probes.Valid { Probes.read v r with flag := fun _ _ => false } v r := by
  intro v r h
  exact Bool.false_ne_true ((h.context_iff ((), (), ()) (v ())).mpr rfl)

/-- The real match slot accepts the correct extension and rejects the other;
the two answers refer to the very same triple and the same minimal data. -/
theorem flags (m : Mode) :
    let d := (atPoint m true).coverage
    let v := (atPoint m true).fields
    let rows := Probes.rows d v
    let p := rows.assemble.symm ⟨(refinedRecord m ℤ).rule, (refinedRecord m ℤ).valid⟩
    let t := ((), (), ())
    (p.val.2.2 t).value (v ()).answer = true ∧
      (p.val.2.2 t).value ((atPoint m false).fields ()).answer = false := by
  intro d v rows p t
  have test (w : ContextFields Bool) :
      (p.val.2.2 t).value w.answer = true ↔ v () = w := by
    rw [Probes.slot_iff]
  refine ⟨(test _).mpr rfl, ?_⟩
  exact Bool.eq_false_iff.mpr fun h => (differs m).2 ((test _).mp h).symm

/-- On the two-patch model, even though all minimal readings are constant,
the extension points distinguish the context names. -/
theorem injective (m : Mode) : Function.Injective (Visibility.twoPatch m).basic.data.fields := by
  intro c d h
  have e := congrArg ContextFields.extension h
  change Selection.mk (Bool × Bool) c = Selection.mk (Bool × Bool) d at e
  exact eq_of_heq (Selection.mk.inj e).2

/-- All candidates at the mixed overlap are tested on the actual extensions.
In particular the root cannot pass as their intersection. -/
theorem mixed (m : Mode) :
    let X := Visibility.twoPatch m
    let t := (Visibility.cover.root, Visibility.patch true, Visibility.patch false)
    ∀ z, (Probes.read X.basic.data.fields X.rule).flag t
      (X.basic.data.fields z).answer = true ↔ (⊥ : Bool × Bool) = z := by
  intro X t z
  exact (Probes.valid_read X.basic.data.fields X.rule).name_iff (injective m) t z

end SHIGURE.Reconstruction.Geometry.Examples.Extensions
