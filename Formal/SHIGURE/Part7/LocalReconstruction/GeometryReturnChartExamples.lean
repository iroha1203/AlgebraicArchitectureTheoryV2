import Formal.SHIGURE.Part7.LocalReconstruction.GeometryContextReturns
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReturnCharts
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryExampleData

/-! # Raw comparisons beyond the image of the context functor (Example 22.2b)

## Implementation notes

The single source context maps to `false`. The target also has an isomorphic
context `true`. A discrete pair would prevent the two context maps from
giving an equivalence. At the second name we can replace the generator
`X` by `-X` over the integers. The generated ideal stays the same, so every
restriction is still valid. Testing only quotient rings would lose the sign.

We use a chart with one variable and one relation index so that the
polynomial test in both modes detects the sign for every coefficient map.
The two possible local data exhibit a second loss in explicit mode.
Two valid comparisons can differ only at the omitted name.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.ReturnCharts

open MvPolynomial

/-- Every pair of context names in the example has exactly one arrow. -/
abbrev Arrow (C : Type) : C → C → Type := fun _ _ => Unit

/-- The unique possible identity and composite on the example graph. -/
def composition (C : Type) : Composition (Arrow C) := ⟨fun _ => (), fun _ _ => ()⟩

/-- The category equations hold for any set of names with these unique arrows. -/
theorem composition_valid (C : Type) : (composition C).Valid :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

/-- Select just the first target name. -/
def forward : OnArrows (Arrow Unit) (Arrow Bool) := ⟨fun _ => false, fun _ => ()⟩

/-- Both targets select the sole source chart for the return tests. -/
def backward : OnArrows (Arrow Bool) (Arrow Unit) := ⟨fun _ => (), fun _ => ()⟩

/-- The omitted context is outside the literal image on names. -/
theorem true_not_mem_range : true ∉ Set.range forward.obj :=
  fun ⟨_, h⟩ => Bool.false_ne_true h

/-- The unique arrows give both natural returns, including the one at `true`. -/
theorem returns : OnArrows.Returns forward backward (composition Unit) (composition Bool) :=
  ⟨⟨fun _ => rfl, fun _ _ => rfl⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩,
    ⟨fun _ => (), fun _ => (), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨fun _ => (), fun _ => (), fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

variable {C D : Type} {m : Mode}

/-- The sign can vary independently at each context. All restrictions fix the variable. -/
def presentation (s : C → Bool) : Raw (Arrow C) (fun _ => chart) ℤ :=
  ⟨fun i _ => if s i then -X () else X (), fun _ => X⟩

/-- Negating a specified generator leaves the whole relation ideal unchanged. -/
theorem relations_eq (s : C → Bool) (i : C) :
    Chart.relations ((presentation s).relation i) = Ideal.span {(X () : MvPolynomial Unit ℤ)} := by
  change Ideal.span (Set.range fun _ : Unit => if s i then -X () else X ()) = _
  rw [Set.range_const]
  cases s i
  · rfl
  · exact Ideal.span_singleton_neg _

/-- The ideal equality proves stability across different signs. The free
substitution is the identity on both directions of every context isomorphism. -/
theorem presentation_valid (s : C → Bool) : (presentation s).Valid (composition C) where
  stable {i j} _ k := by
    change MvPolynomial.map (RingHom.id ℤ) ((presentation s).relation j k) ∈ _
    rw [MvPolynomial.map_id, relations_eq, ← relations_eq s j]
    exact Ideal.subset_span ⟨k, rfl⟩
  unit _ x := MvPolynomial.map_id x
  mul _ _ x := by
    change MvPolynomial.map (RingHom.id ℤ) x =
      MvPolynomial.map (RingHom.id ℤ) (MvPolynomial.map (RingHom.id ℤ) x)
    simp only [MvPolynomial.map_id]

/-- The unique variable maps to itself in both conventions. Evaluating at
one distinguishes the two signs on each chart reached by the context map. -/
theorem preserves_iff {f : OnArrows (Arrow C) (Arrow D)}
    (a : RawMap m f (fun _ => chart) (fun _ => chart) ℤ ℤ) (s : D → Bool) :
    a.Preserves (presentation fun _ => false) (presentation s) ↔
      ∀ i, s (f.obj i) = false := by
  constructor
  · intro h i
    have e : (X () : MvPolynomial Unit ℤ) = (if s (f.obj i) then -X () else X ()) :=
      (a.variable_apply i ()).symm.trans (h.relations i ())
    cases hs : s (f.obj i) with
    | false => rfl
    | true =>
      rw [hs, if_pos rfl] at e
      have v := congrArg (MvPolynomial.eval fun _ : Unit => (1 : ℤ)) e
      rw [map_neg, eval_X] at v
      exact False.elim ((by decide : (1 : ℤ) ≠ -1) v)
  · intro h
    refine ⟨fun _ _ => rfl, ?_, fun {i _} _ x => a.variable_apply i x⟩
    intro i k
    change a.polynomial i (X ()) = if s (f.obj i) then -X () else X ()
    rw [h i]
    exact a.variable_apply i ()

/-- The source chart uses the positive generator. -/
def source : Raw (Arrow Unit) (fun _ => chart) ℤ := presentation fun _ => false

/-- Only the target name outside the image has a negative generator. -/
def signedTarget : Raw (Arrow Bool) (fun _ => chart) ℤ := presentation id

/-- The signed target has inverse restrictions on the actual chart rings,
including the two arrows crossing between opposite signs. -/
theorem signed_restrictions_inverse (i j : Bool) (x : signedTarget.Sections i) :
    signedTarget.restrict (presentation_valid id) (i := i) (j := j) ()
      (signedTarget.restrict (presentation_valid id) (i := j) (j := i) () x) = x := by
  rw [← Raw.restrict_mul]
  exact signedTarget.restrict_unit (presentation_valid id) i x

/-- The forward tests accept the change in both modes. Every comparison
indexed by all target contexts fails the relation test at the second name. -/
theorem forward_only (m : Mode) :
    (∃ a : RawMap m forward (fun _ => chart) (fun _ => chart) ℤ ℤ,
      a.Preserves source signedTarget) ∧
    ¬ ∃ a : ReturnChart m backward (fun _ => chart) (fun _ => chart) ℤ ℤ,
      a.Preserves (source.reindex backward) signedTarget := by
  refine ⟨⟨⟨RingHom.id _, fun _ => m.identity chart⟩, (preserves_iff _ id).mpr fun _ => rfl⟩, ?_⟩
  rintro ⟨a, h⟩
  exact Bool.false_ne_true (((preserves_iff a id).mp h) true).symm

/-- Equality after fixed coefficient transport holds on the forward image
and fails on the full target for every choice of coefficient homomorphism. -/
theorem fixed_transport (b : ℤ →+* ℤ) :
    source.change b = signedTarget.reindex forward ∧
      (source.reindex backward).change b ≠ signedTarget := by
  refine ⟨(RawMap.fixed_iff (p := source) (q := signedTarget) (f := forward) b rfl).mp
    ((preserves_iff _ id).mpr fun _ => rfl), ?_⟩
  intro h
  let a : ReturnChart .fixed backward (fun _ => chart) (fun _ => chart) ℤ ℤ :=
    RawMap.fixed _ b rfl
  exact (forward_only .fixed).2 ⟨a, (ReturnChart.fixed_iff (g := backward)
    (p := source) (q := signedTarget) a).mpr h⟩

/-- Copying the source generator to both names passes all target arrow
and generator tests, even when the local-data bijections vary. -/
theorem unsigned_preserves (a : ReturnChart m backward (fun _ => chart) (fun _ => chart) ℤ ℤ) :
    a.Preserves (source.reindex backward) (source.reindex backward) :=
  (preserves_iff a (fun _ => false)).mpr fun _ => rfl

/-- The comparison with identity links at both target names in either mode. -/
def canonical (m : Mode) : ReturnChart m backward (fun _ => chart) (fun _ => chart) ℤ ℤ :=
  RawMap.identity m _ _ _

/-- With equal generators, the recovered comparisons commute on sections
for every target arrow, including those with no forward preimage. -/
theorem canonical_natural (m : Mode) {i j : Bool} (u : Arrow Bool i j)
    (x : source.Sections (backward.obj j)) :
    (unsigned_preserves (canonical m)).quotient i
      (source.restrict (presentation_valid fun _ : Unit => false) (backward.map u) x) =
    (source.reindex backward).restrict (presentation_valid fun _ : Bool => false) u
      ((unsigned_preserves (canonical m)).quotient j x) :=
  ReturnChart.natural (g := backward) (p := source) (q := source.reindex backward)
    (unsigned_preserves (canonical m)) (presentation_valid fun _ : Unit => false)
    (presentation_valid fun _ : Bool => false) u x

/-- Exchange the two local data at exactly the name outside the forward image. -/
def swapped : ReturnChart .explicit backward (fun _ => chart) (fun _ => chart) ℤ ℤ :=
  ⟨RingHom.id ℤ, fun i =>
    (⟨Equiv.refl _, fun _ => if i then Equiv.swap false true else Equiv.refl _,
      Equiv.refl _⟩ : Renaming chart chart)⟩

/-- Two valid explicit comparisons become identical upon restriction to
the forward graph. Their values at the other target distinguish them. -/
theorem explicit_distinct :
    (canonical .explicit).Preserves (source.reindex backward) (source.reindex backward) ∧
    swapped.Preserves (source.reindex backward) (source.reindex backward) ∧
    (canonical .explicit).reindex forward = swapped.reindex forward ∧
    canonical .explicit ≠ swapped := by
  refine ⟨unsigned_preserves _, unsigned_preserves _, rfl, ?_⟩
  intro h
  have e := congrArg (fun a : ReturnChart .explicit backward (fun _ => chart)
    (fun _ => chart) ℤ ℤ => (a.atChart true).data () false) h
  exact Bool.false_ne_true (e.trans (Equiv.swap_apply_left false true))

end SHIGURE.Reconstruction.Geometry.Examples.ReturnCharts
