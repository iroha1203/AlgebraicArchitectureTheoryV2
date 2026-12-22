import Formal.SHIGURE.Part7.LocalReconstruction.RelativeCommaFields
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeEntryFields

/-! # Comparisons of native records with variable words (Setting 22.4)

## Implementation notes

The two records can use different representatives of a theory map. Check
equality of their classes separately from the square on the disjoint unions
of the carriers. Comparing the words by literal equality would lose some
arrows of Definition 8.1. The comma category tests the square on the two
actual endpoint maps. Applying the core construction last retains both
directions and the two inverse equations without requiring either state
map to be invertible.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.Relative.Fields

open CategoryTheory Geometry ConstrainedChanges.VariableNativeRecords

variable {S T : Theory.{u}}

/-- Directed comparison fields for Definition 8.1. The discrete factor uses
only class equality. The two maps in the square have independent graph rows. -/
def squares (x y : Entry S T) : Rows.{u,u} (presentation x ⟶ presentation y) :=
  let diagrams := comma (structures S.signature) (structures T.signature)
    (fun a b => Rows.graph a b) (taggedCarrier S.signature) (taggedCarrier T.signature)
  ((diagrams.arrows (diagram x) (diagram y)).check (fun _ =>
    Theory.ofInterpretation x.interpretation = Theory.ofInterpretation y.interpretation)).pack
    { toFun := fun t => (Discrete.eqToHom t.property, t.val)
      invFun := fun f => ⟨f.2, Discrete.eq_of_hom f.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl }

/-- Theorem 22.5 at one directed square. Its two projections recover
precisely the supplied endpoint graphs. -/
theorem square_components (x y : Entry S T) (t : (squares x y).Data) :
    ((squares x y).assemble t).2.left =
      ((structures S.signature).arrows x.change.X y.change.X).assemble t.val.val.1 ∧
    ((squares x y).assemble t).2.right =
      ((structures T.signature).arrows x.change.Y y.change.Y).assemble t.val.val.2 :=
  comma_components (structures S.signature) (structures T.signature)
    (fun a b => Rows.graph a b) (taggedCarrier S.signature) (taggedCarrier T.signature)
    (diagram x) (diagram y) t.val

/-- Setting 22.4 for the raw base of the variable native records. First take
the directed squares, then check the two composites on the induced category. -/
def variableBase (S T : Theory.{u}) : Fields.{u+1,u,u} (Base S T) :=
  let directed : Fields.{u+1,u,u} (InducedCategory _ (@presentation S T)) :=
    { objects := entries S T
      arrows := fun x y => (squares x y).pack (InducedCategory.homEquiv (X := x) (Y := y)).symm }
  directed.core

/-- Passing to the base keeps the full representative and every state slot
of the original output record of Definition 8.1. -/
theorem variable_base_entry (t : (variableBase S T).objects.Data) :
    entry ((variableBase S T).objects.assemble t) = (entries S T).assemble t := rfl

/-- Both the forward and the inverse square of the base comparison recover
the given local components, as required for fixed identifications in §22.3. -/
theorem variable_base_squares (x y : Base S T) (t : ((variableBase S T).arrows x y).Data) :
    (((variableBase S T).arrows x y).assemble t).iso.hom.hom =
      (squares (entry x) (entry y)).assemble t.val.1 ∧
    (((variableBase S T).arrows x y).assemble t).iso.inv.hom =
      (squares (entry y) (entry x)).assemble t.val.2 :=
  ⟨rfl, rfl⟩

/-- Theorem 22.5 before admission. Prescribing the endpoint isomorphisms
gives a unique local comparison exactly when the theory classes agree and
the tagged states commute. Both directions of each isomorphism are retained. -/
theorem variable_base_comparison_iff (x y : Base S T)
    (l : (entry x).change.X ≅ (entry y).change.X) (r : (entry x).change.Y ≅ (entry y).change.Y) :
    (∃! t : ((variableBase S T).arrows x y).Data,
      let g := ((variableBase S T).arrows x y).assemble t
      g.iso.hom.hom.2.left = l.hom ∧ g.iso.hom.hom.2.right = r.hom ∧
      g.iso.inv.hom.2.left = l.inv ∧ g.iso.inv.hom.2.right = r.inv) ↔
    Theory.ofInterpretation (entry x).interpretation =
        Theory.ofInterpretation (entry y).interpretation ∧
      (taggedCarrier S.signature).map l.hom ≫ (diagram (entry y)).hom =
        (diagram (entry x)).hom ≫ (taggedCarrier T.signature).map r.hom := by
  constructor
  · rintro ⟨t, ht, _⟩
    let g := ((variableBase S T).arrows x y).assemble t
    refine ⟨Discrete.eq_of_hom g.iso.hom.hom.1, ?_⟩
    rw [← ht.1, ← ht.2.1]
    exact g.iso.hom.hom.2.w
  · rintro ⟨he, hw⟩
    let g : x ⟶ y := ConstrainedChanges.VariableNativeRecords.compare
      ((Theory.ofInterpretation_eq_iff _ _).mp he) l r hw
    obtain ⟨t, ht⟩ := ((variableBase S T).arrows x y).assemble.surjective g
    refine ⟨t, ?_, ?_⟩
    · dsimp only
      rw [ht]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · intro t' ht'
      apply ((variableBase S T).arrows x y).assemble.injective
      rw [ht]
      apply Core.hom_ext
      apply InducedCategory.hom_ext
      refine Prod.ext (Subsingleton.elim _ _) ?_
      exact Comma.hom_ext _ _ ht'.1 ht'.2.1

namespace VariableBaseExamples

open Chapter2.IdempotentSwap FiniteDetermination.UnaryPowers

/-- Test Definition 8.1 on the two-point swap of Chapter 2 with an arbitrary
power translation and an independently chosen state function. -/
def powerState (n : ℕ) (f : Bool → Bool) : Base unrestricted unrestricted :=
  ⟨(⟨interpretation n, ⟨swap, swap, fun _ => f⟩⟩ : Entry unrestricted unrestricted)⟩

/-- Keeping even a constant state fixed, the local square exists exactly
when the translation powers agree. The successor model separates their classes. -/
theorem power_comparison_iff (m n : ℕ) :
    Nonempty ((variableBase unrestricted unrestricted).arrows
      (powerState m (fun _ => false)) (powerState n (fun _ => false))).Data ↔ m = n := by
  constructor
  · rintro ⟨t⟩
    let g := ((variableBase unrestricted unrestricted).arrows
      (powerState m (fun _ => false)) (powerState n (fun _ => false))).assemble t
    exact arrow_injective (Discrete.eq_of_hom g.iso.hom.hom.1)
  · rintro rfl
    exact ⟨((variableBase unrestricted unrestricted).arrows _ _).assemble.symm (𝟙 _)⟩

/-- The state constantly false sends the edge from false to true to a
nonexistent loop. Even before this failed preservation test, the local
comparison to the state constantly true retains the swap in both directions. -/
theorem comparison_before_preservation :
    (∃ t : ((variableBase unrestricted unrestricted).arrows
      (powerState 1 (fun _ => false)) (powerState 1 (fun _ => true))).Data,
      let g := ((variableBase unrestricted unrestricted).arrows
        (powerState 1 (fun _ => false)) (powerState 1 (fun _ => true))).assemble t
      g.iso.hom.hom.2.right.onSort () false = true ∧ g.iso.inv.hom.2.right.onSort () true = false) ∧
    ¬ (entry (powerState 1 (fun _ => false))).change.rawPrimitivePreserves := by
  constructor
  · let f : swap ⟶ swap :=
      { onSort := fun _ => Bool.not
        total_comm := fun _ _ => rfl
        relation_mem := fun r => nomatch r
        partial_mem := fun p => nomatch p
        partial_comm := fun p => nomatch p
        quantity_comm := fun q => nomatch q }
    let e : swap ≅ swap := ⟨f, f, StructureMap.ext fun _ b => Bool.not_not b,
      StructureMap.ext fun _ b => Bool.not_not b⟩
    obtain ⟨t, ht, _⟩ := (variable_base_comparison_iff
      (powerState 1 (fun _ => false)) (powerState 1 (fun _ => true)) (Iso.refl swap) e).mpr
      ⟨rfl, rfl⟩
    exact ⟨t, congrArg (fun k : swap ⟶ swap => k.onSort () false) ht.2.1,
      congrArg (fun k : swap ⟶ swap => k.onSort () true) ht.2.2.2⟩
  intro h
  have edge := h.operation (.total ()) (Assignment.cons false Assignment.empty) true
    ((swap.graph_total_iff () _ _).mpr rfl)
  obtain ⟨xs, args, out⟩ := edge
  have a : false = xs .here := args .here
  have b : Bool.not (xs .here) = false := (swap.graph_total_iff () xs false).mp out
  rw [← a] at b
  exact Bool.false_ne_true b.symm

/-- At the same power, a constant state and the identity have no comparison.
The square would force an invertible endpoint map to collapse both points. -/
theorem state_mismatch (n : ℕ) :
    ¬ Nonempty ((variableBase unrestricted unrestricted).arrows
      (powerState n (fun _ => false)) (powerState n id)).Data := by
  rintro ⟨t⟩
  let x := powerState n (fun _ => false)
  let g := ((variableBase unrestricted unrestricted).arrows x (powerState n id)).assemble t
  have sq (a : Bool) :
      g.iso.hom.hom.2.left.onSort () a = g.iso.hom.hom.2.right.onSort () false :=
    @sigma_mk_injective _ swap.carrier () _ _
      (ConcreteCategory.congr_hom g.iso.hom.hom.2.w ⟨(), a⟩)
  have back (a : Bool) : g.iso.inv.hom.2.left.onSort () (g.iso.hom.hom.2.left.onSort () a) = a :=
    congrArg (fun f : x.of ⟶ x.of => f.hom.2.left.onSort () a) g.iso.hom_inv_id
  exact Bool.false_ne_true ((back false).symm.trans
    ((congrArg (g.iso.inv.hom.2.left.onSort ()) ((sq false).trans (sq true).symm)).trans (back true)))

end VariableBaseExamples

end SHIGURE.Reconstruction.Relative.Fields
