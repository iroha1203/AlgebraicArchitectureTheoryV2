import Formal.SHIGURE.Part7.LocalReconstruction.GeometrySignedLaws
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleComparisons

/-! # Signed and directed law comparisons in Example 22.2b

## Implementation notes

Two names for the same tested equation let an index map identify names while
preserving every evaluation and detector. The two axes have Boolean coordinates.
A constant reading leaves one coordinate value unobserved, so the commuting
square alone cannot force an inverse on the whole fiber. The singleton index
and axis of the original example would hide the index and selection failures.

The predicate tests the tag of an actual structure object. Selecting just one
axis lets us test the two reverse implications separately on endomorphisms
of the same record. For the positive transport we allow the coordinate to vary
with the object and query both graphs of each Boolean permutation.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.SignedLaws

/-- Double the equation and axis names of Example 22.2b, keeping their original fibers. -/
abbrev paired : LawTypes where
  Index := Bool
  Input _ := laws.Input ()
  Term _ := laws.Term ()
  Result _ := laws.Result ()
  Detector _ := laws.Detector ()
  Quantity := laws.Quantity
  Value := laws.Value
  Predicate := laws.Predicate
  Axis := Bool
  Coordinate _ := laws.Coordinate ()

/-- Both names use the original two terms, designated inputs and detector. -/
def copies : Equations paired :=
  ⟨fun _ => equations.role (), fun _ => equations.sides (), fun _ => equations.specified (),
    fun _ => equations.eval (), fun _ => equations.detector (), fun _ => equations.detects ()⟩

/-- The tag predicate and the selected axis each have a positive and a negative instance. -/
def readings (c : Tagged → Bool) : Quantities Tagged paired :=
  ⟨quantities.value, fun _ x => x.2 = false, fun i => i = false, fun _ => c⟩

/-- Realize every coordinate assignment in a complete record of Example 22.2b.
The original cover and both context arrows serve both copies of the law. -/
def pairedRecord (m : Mode) (c : Tagged → Bool) : Record m true Unit where
  names := { names ℤ with law := paired }
  data :=
    { base := base
      operations := operations
      equations := copies
      sensors := ⟨fun _ => sensors.code (), fun _ => sensors.answers (), fun _ => sensors.sample ()⟩
      quantities := readings c
      context := ⟨arrows, fun _ => inferInstanceAs (CommRing ℤ), fun _ => RingHom.id ℤ,
        fun _ _ => (0 : ℤ)⟩
      extension := (exampleRecord m ℤ).data.extension
      coverage := ⟨fun _ _ => True, fun _ _ => True, fun d => d = cover⟩
      ring := inferInstanceAs (CommRing ℤ)
      raw := raw ℤ
      realization := realization }
  valid :=
    { base := base_valid
      operations := operations_valid
      equations := ⟨fun _ => equations_valid.unique (), fun _ => equations_valid.holds ()⟩
      sensors := ⟨fun _ => sensors_valid.bits (), fun _ => sensors_valid.input ()⟩
      sound := fun _ _ d _ h => False.elim (Circuit.Code.reject_never d h)
      context := ⟨arrows_valid, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
      coverage := by
        intro d hd
        change d = cover at hd
        subst d
        exact ⟨(coverage_valid ℤ cover rfl).1, fun _ _ => Or.inl ⟨(), trivial⟩, fun _ _ => trivial⟩
      role := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      raw := raw_valid ℤ
      gluing := by
        intro _ d hd
        change d = cover at hd
        subst d
        exact extend ℤ
      realization := realization_valid }

/-- The signed identity passes both tests on the paired record, for any coordinate reading. -/
theorem identity_valid (c : Tagged → Bool) :
    (SignedLaw.identity paired).toLaw.Preserves id copies (readings c) copies (readings c) ∧
    (SignedLaw.identity paired).toLaw.Reflects id (readings c) (readings c) :=
  ⟨LawMap.preserves_id _ _, LawMap.reflects_id _⟩

/-- Exchange the equation names and both coordinate values over each fixed axis. -/
def exchange : SignedLaw paired paired :=
  { SignedLaw.identity paired with
    index := Bool.involutive_not.toPerm
    coordinate := fun _ => Bool.involutive_not.toPerm }

/-- Complementing the target reading makes the coordinate square commute at every
object, including when the two object tags give distinct coordinate values. -/
theorem exchange_valid (c : Tagged → Bool) :
    exchange.toLaw.Preserves id copies (readings c) copies (readings (Bool.not ∘ c)) ∧
    exchange.toLaw.Reflects id (readings c) (readings (Bool.not ∘ c)) :=
  ⟨{ (identity_valid c).1 with coordinate := fun _ _ => rfl }, ⟨fun _ _ => id, fun _ => id⟩⟩

/-- Query every forward and inverse slot of the exchanged indices and coordinates.
The two graph answers include the negative entries on the diagonal. -/
theorem exchange_slots (i x y : Bool) :
    let t := (SignedLaw.rows paired paired).assemble.symm exchange
    ((t.1.1.val.1.graph () x y ↔ (!x) = y) ∧
      (t.1.1.val.2.graph () y x ↔ (!y) = x)) ∧
    (((t.2.2.2.2 i).val.1.graph () x y ↔ (!x) = y) ∧
      ((t.2.2.2.2 i).val.2.graph () y x ↔ (!y) = x)) := by
  let t := (SignedLaw.rows paired paired).assemble.symm exchange
  have e : (SignedLaw.rows paired paired).assemble t = exchange :=
    (SignedLaw.rows paired paired).assemble.apply_symm_apply _
  have hi := SignedLaw.index_slots t x y
  have hc := SignedLaw.coordinate_slots t i x y
  rw [e] at hi hc
  exact ⟨hi, hc⟩

/-- The common constant coordinate in the four independent failures of Example 22.2b. -/
def constant : Quantities Tagged paired := readings fun _ => false

/-- Identify the two tested equation names, leaving the entire signature fixed. -/
def mergeIndices : LawMap paired paired :=
  { LawMap.identity paired with index := fun _ => false }

/-- Every directed and reflection test passes, but no inverse index graph exists. -/
theorem mergeIndices_no_lift :
    mergeIndices.Preserves id copies constant copies constant ∧
    mergeIndices.Reflects id constant constant ∧
    ¬ ∃ f : SignedLaw paired paired, f.toLaw = mergeIndices := by
  refine ⟨{ LawMap.preserves_id copies constant with role := fun _ => rfl },
    ⟨fun _ _ => id, fun _ => id⟩, ?_⟩
  rintro ⟨f, hf⟩
  have e := congrArg LawMap.index hf
  exact Bool.false_ne_true (f.index.injective ((congrFun e false).trans (congrFun e true).symm))

/-- Collapse the coordinate of the selected axis alone, retaining all equation names. -/
def mergeCoordinates : LawMap paired paired :=
  { LawMap.identity paired with coordinate := fun i x => i && x }

/-- All objects read false, so a noninjective coordinate map passes every directed
square and both reflection tests but cannot be the forward part of a signed map. -/
theorem mergeCoordinates_no_lift :
    mergeCoordinates.Preserves id copies constant copies constant ∧
    mergeCoordinates.Reflects id constant constant ∧
    ¬ ∃ f : SignedLaw paired paired, f.toLaw = mergeCoordinates := by
  refine ⟨{ LawMap.preserves_id copies constant with
    coordinate := fun i _ => by cases i <;> rfl }, ⟨fun _ _ => id, fun _ => id⟩, ?_⟩
  rintro ⟨f, hf⟩
  have e (x : Bool) : f.toLaw.coordinate false x = false := by rw [hf]; rfl
  exact Bool.false_ne_true ((f.coordinate false).injective ((e false).trans (e true).symm))

/-- Collapsing the tag preserves predicate truth and reflects selection.
At the second tag, the predicate becomes true only after transport. -/
theorem predicate_not_reflected :
    let f := (SignedLaw.identity paired).toLaw
    f.Preserves collapse.objects.obj copies constant copies constant ∧
    (∀ i, constant.selected (f.axis i) → constant.selected i) ∧
    ¬ f.Reflects collapse.objects.obj constant constant := by
  refine ⟨{ LawMap.preserves_id copies constant with predicate := fun _ _ _ => rfl },
    fun _ => id, ?_⟩
  intro h
  exact Bool.false_ne_true (h.predicate () (marked false false, true) rfl).symm

/-- Signed comparisons permit a directed axis map even when all fiber maps are identities. -/
def mergeAxes : SignedLaw paired paired :=
  { SignedLaw.identity paired with axis := fun _ => false }

/-- Merging the unselected axis into the selected one preserves selection and
reflects the predicate on every object, but fails the reverse selection test. -/
theorem selection_not_reflected :
    let f := mergeAxes.toLaw
    f.Preserves id copies constant copies constant ∧
    (∀ i x, constant.predicate (f.predicate i) x → constant.predicate i x) ∧
    ¬ f.Reflects id constant constant := by
  refine ⟨{ LawMap.preserves_id copies constant with selected := fun _ _ => rfl },
    fun _ _ => id, ?_⟩
  intro h
  exact Bool.false_ne_true (h.selected true rfl).symm

/-- Test a base and law comparison on the paired records, with identity
context, chart and realization comparisons in either raw convention. -/
def directed (m : Mode) (c d : Tagged → Bool) (b : BaseMap Bool Bool Step Bool Bool Step)
    (f : LawMap paired paired) : Components (pairedRecord m c) (pairedRecord m d) :=
  { Components.identity (pairedRecord m c) with base := b, law := f }

/-- All four failures are endomorphisms of one complete record in the directed
category of Example 22.2b. The exchange is also a comparison of complete records
when their coordinates read the tag and its complement respectively. -/
theorem directed_valid (m : Mode) :
    let b := BaseMap.identity Bool Bool Step
    let c := fun _ : Tagged => false
    (directed m c c b mergeIndices).Valid ∧
    (directed m c c b mergeCoordinates).Valid ∧
    (directed m c c collapse (SignedLaw.identity paired).toLaw).Valid ∧
    (directed m c c b mergeAxes.toLaw).Valid ∧
    (directed m Prod.snd (Bool.not ∘ Prod.snd) b exchange.toLaw).Valid := by
  have h := Components.valid_id (pairedRecord m fun _ => false)
  refine ⟨⟨h.base, mergeIndices_no_lift.1, ?_, ?_, ?_, h.raw, h.realization⟩,
    ⟨h.base, mergeCoordinates_no_lift.1, ?_, ?_, ?_, h.raw, h.realization⟩,
    ⟨collapse_valid, predicate_not_reflected.1, ?_, ?_, ?_, h.raw, h.realization⟩,
    ⟨h.base, selection_not_reflected.1, ?_, ?_, ?_, h.raw, h.realization⟩,
    ⟨h.base, (exchange_valid Prod.snd).1, ?_, ?_, ?_, h.raw, h.realization⟩⟩
  all_goals
    first
    | exact ⟨h.sensors.code, h.sensors.sample⟩
    | exact ⟨h.context.functor, h.context.natural, fun _ _ => rfl⟩
    | exact ⟨fun _ _ => id, fun _ _ => id, fun _ => id⟩

end SHIGURE.Reconstruction.Geometry.Examples.SignedLaws
