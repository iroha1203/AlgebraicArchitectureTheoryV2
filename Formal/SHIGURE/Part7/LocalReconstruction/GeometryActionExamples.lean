import Formal.SHIGURE.Part7.LocalReconstruction.GeometryFiberActions
import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedExamples

/-! # Realization actions beyond the designated arrows (Example 22.2b)

## Implementation notes

The two parallel context arrows of `realization` act identically. A flip of
supports separates the full space of restrictions from this image. To test
conjugation we vary the realization bijections of the actual signed projection.
The two permutations of Bool commute, so conjugating a permutation would
hide this variation. Conjugating a constant changes its value by the chosen
bijection. Two distinct constants also detect the order of observable maps.

For the reading tests we keep the same arrows and mark one point in each
fiber. This gives a single valid realization for three independent failures.
The family test follows from `Realization.Valid.selected` on every valid
object, so its separate failure uses a smaller family before validation.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.FiberActions

open CategoryTheory

/-- A triple on the fibers of Example 22.2b that changes only the support. -/
def flipSupport : FiberArrow realizationTypes () () := ⟨Bool.not, id, id⟩

/-- All readings in the signed example survive this flip, while the support
at false distinguishes it from every designated action. -/
theorem flip_restriction :
    flipSupport.Restriction realization base.member ∧
      ∀ e : Bool, flipSupport ≠ FiberArrow.ofEdge realization (i := ()) (j := ()) e :=
  ⟨⟨fun _ _ => id, fun _ => id, fun _ => id, fun _ => realization_valid.selected _ _⟩,
    fun _ h => Bool.false_ne_true (congrArg (fun g => g.support false) h).symm⟩

/-- Reassembling the signed comparison in either diagram convention recovers
the flip action even though no designated arrow produces the flip. -/
theorem signed_recovers_flip (diagrams : Bool) :
    ∃ t : (SignedRecord.comparisons (signedRecord .explicit diagrams (ℤ × ℤ))
      (signedRecord .explicit diagrams ℤ)).Data,
      let p := (SignedRecord.comparisons _ _).assemble t
      p = signedProjection .explicit diagrams ∧
      p.val.realization.transport flipSupport = flipSupport ∧
      (p.val.realization.transport flipSupport).Restriction realization base.member := by
  obtain ⟨t, ht, _⟩ := signed_recovered .explicit diagrams
  refine ⟨t, ht, ?_⟩
  rw [ht]
  exact ⟨rfl, flip_restriction.1⟩

/-- Mark false on each fiber while retaining all context actions and both Atoms. -/
def pointed : Realization Bool (fun _ _ : Unit => Bool) realizationTypes :=
  { realization with
    supports := fun _ x _ => x = false
    axes := fun _ x => x = false
    observables := fun _ x => x = false }

/-- Both designated arrows still satisfy every action and reading law.
Each arrow induces a restriction on the same marked fibers. -/
theorem pointed_valid :
    pointed.Valid arrows base.member ∧
      ∀ e : Bool, (FiberArrow.ofEdge pointed (i := ()) (j := ()) e).Restriction
        pointed base.member := by
  have h : pointed.Valid arrows base.member :=
    { realization_valid with
      selected := fun _ _ _ _ => trivial
      supports := fun _ _ _ => id
      axes := fun _ _ => id
      observables := fun _ _ => id }
  exact ⟨h, fun e => FiberArrow.ofEdge_restriction h e⟩

/-- Only the support test fails for the same flip on the marked realization. -/
theorem support_test_independent :
    (∀ x, pointed.axes () x → pointed.axes () (flipSupport.axis x)) ∧
    (∀ x, pointed.observables () x → pointed.observables () (flipSupport.observable x)) ∧
    (∀ x y, pointed.supports () (flipSupport.support x) y → base.member y) ∧
    ¬ flipSupport.Restriction pointed base.member :=
  ⟨fun _ => id, fun _ => id, fun _ => pointed_valid.1.selected _ _,
    fun h => Bool.false_ne_true (h.supports false false rfl).symm⟩

/-- Flipping only the axis violates its reading and keeps the other three tests. -/
theorem axis_test_independent :
    let g : FiberArrow realizationTypes () () := ⟨id, Bool.not, id⟩
    (∀ x y, pointed.supports () x y → pointed.supports () (g.support x) y) ∧
    (∀ x, pointed.observables () x → pointed.observables () (g.observable x)) ∧
    (∀ x y, pointed.supports () (g.support x) y → base.member y) ∧
    ¬ g.Restriction pointed base.member :=
  ⟨fun _ _ => id, fun _ => id, fun _ => pointed_valid.1.selected _ _,
    fun h => Bool.false_ne_true (h.axes false rfl).symm⟩

/-- A flip on the observable alone fails the backward reading test. -/
theorem observable_test_independent :
    let g : FiberArrow realizationTypes () () := ⟨id, id, Bool.not⟩
    (∀ x y, pointed.supports () x y → pointed.supports () (g.support x) y) ∧
    (∀ x, pointed.axes () x → pointed.axes () (g.axis x)) ∧
    (∀ x y, pointed.supports () (g.support x) y → base.member y) ∧
    ¬ g.Restriction pointed base.member :=
  ⟨fun _ _ => id, fun _ => id, fun _ => pointed_valid.1.selected _ _,
    fun h => Bool.false_ne_true (h.observables false rfl).symm⟩

/-- A constant triple lets all three component values be read at one point. -/
def constant (b : Bool) : FiberArrow realizationTypes () () :=
  ⟨fun _ => b, fun _ => b, fun _ => b⟩

/-- Reducing the family to false leaves all three reading implications intact.
The support true had no reading of the excluded Atom, but its image reads it.
This failure also precludes validity for the smaller family. -/
theorem selected_test_independent :
    let g := constant false
    let p := fun a : Bool => a = false
    (∀ x y, pointed.supports () x y → pointed.supports () (g.support x) y) ∧
    (∀ x, pointed.axes () x → pointed.axes () (g.axis x)) ∧
    (∀ x, pointed.observables () x → pointed.observables () (g.observable x)) ∧
    ¬ pointed.supports () true true ∧ pointed.supports () (g.support true) true ∧
    ¬ g.Restriction pointed p ∧ ¬ pointed.Valid arrows p :=
  ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, Bool.false_ne_true.symm, rfl,
    fun h => Bool.false_ne_true (h.selected true true rfl).symm,
    fun h => Bool.false_ne_true (h.selected () false true rfl).symm⟩

/-- The first constant supplies the composite observable. Computing in the
forward order would give the other value, as for support and axis. -/
theorem observable_order :
    let g := constant false
    let h := constant true
    (g.comp h).support false = true ∧ (g.comp h).axis false = true ∧
    (g.comp h).observable false = false ∧
    (g.comp h).observable false ≠ h.observable (g.observable false) :=
  ⟨rfl, rfl, rfl, Bool.false_ne_true⟩

/-- Replace all three fiber bijections in the signed projection of Example 22.2b.
Both context arrows act trivially, so each naturality square still commutes. -/
def flippedProjection (diagrams : Bool) :
    signedRecord .explicit diagrams (ℤ × ℤ) ⟶ signedRecord .explicit diagrams ℤ :=
  let flip := Equiv.swap false true
  ⟨{ signedMap .explicit with
      realization := ⟨fun _ => flip, fun _ => flip, fun _ => flip⟩ },
    { signed_valid .explicit diagrams with
      realization := ⟨fun _ _ _ => id, fun _ _ => id, fun _ _ => id,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
      readings := fun _ => ⟨fun _ _ _ => id, fun _ _ => id, fun _ _ => id⟩ }⟩

/-- The two signed comparisons agree on every designated action despite
the change to all three realization bijections. -/
theorem same_designated_actions (diagrams : Bool) (e : Bool) :
    let g := FiberArrow.ofEdge realization (i := ()) (j := ()) e
    (flippedProjection diagrams).val.realization.transport g =
      (signedProjection .explicit diagrams).val.realization.transport g :=
  ((flippedProjection diagrams).property.realization.transport_edge e).trans
    ((signedProjection .explicit diagrams).property.realization.transport_edge e).symm

/-- Conjugation of constant triples detects the choice of signed comparison
and the input triple. The two inputs give distinct images under the same map. -/
theorem conjugation_distinguishes (diagrams : Bool) :
    let p := (signedProjection .explicit diagrams).val.realization
    let q := (flippedProjection diagrams).val.realization
    p.transport (constant false) = constant false ∧
    q.transport (constant false) = constant true ∧
    q.transport (constant true) = constant false ∧
    p.transport (constant false) ≠ q.transport (constant false) ∧
    q.transport (constant false) ≠ q.transport (constant true) :=
  ⟨rfl, rfl, rfl, fun h => Bool.false_ne_true (congrArg (fun g => g.support false) h),
    fun h => Bool.false_ne_true (congrArg (fun g => g.observable false) h).symm⟩

end SHIGURE.Reconstruction.Geometry.Examples.FiberActions
