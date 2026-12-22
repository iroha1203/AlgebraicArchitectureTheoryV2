import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRefined
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryVisibilityExamples

/-! # Complete records on the two singleton patches (Example 22.2b)

## Implementation notes

Object names retain the whole configuration. Only identical configurations
are connected, so the action can preserve every endpoint entry by identity.
Constant integer charts and observables keep the data away from the cover
fixed. The optional extension test is off to isolate the effect of choosing
the triple intersections. Both records still have a chart at the root.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.Visibility

/-- The discrete category of configurations, with both relations supported
on the input family and the configuration itself as formation output. -/
def discrete : Operations names.Atom names.Op where
  related F x y := x ∈ F ∧ y ∈ F
  identified F x y := x ∈ F ∧ y ∈ F ∧ x = y
  formation := ⟨id, fun _ => ⟨Unit, ()⟩, fun _ => ⟨Unit, ()⟩, id⟩
  compose := ⟨fun _ => ⟨rfl⟩, fun p q => ⟨p.down.trans q.down⟩⟩
  act _ := id

/-- Equal endpoints transport the three predicates of any configuration. -/
theorem discrete_valid : discrete.Valid where
  support _ _ _ h := h.elim id fun p => ⟨p.1, p.2.1⟩
  formation _ := rfl
  action {i j} f := by
    change i.Preserves j id
    rw [f.down]
    exact Configuration.preserves_id _
  category := by constructor <;> intros <;> exact Subsingleton.elim _ _
  unit _ _ := rfl
  mul _ _ _ := rfl

/-- The same presentation by the relation X = 0 at each subset, with X sent to X. -/
def charts : Raw names.Arrow names.chart ℤ :=
  ⟨fun _ _ => MvPolynomial.X (), fun _ => MvPolynomial.X⟩

/-- Substitution on the raw polynomial rings fixes the generator along every inclusion. -/
theorem charts_valid : charts.Valid composition where
  stable {i j} _ k := by
    change MvPolynomial.map (RingHom.id ℤ) (charts.relation j k) ∈ _
    rw [MvPolynomial.map_id]
    exact Ideal.subset_span ⟨k, rfl⟩
  unit _ x := MvPolynomial.map_id x
  mul _ _ x := by
    change MvPolynomial.map (RingHom.id ℤ) x =
      MvPolynomial.map (RingHom.id ℤ) (MvPolynomial.map (RingHom.id ℤ) x)
    simp only [MvPolynomial.map_id]

/-- A total required equation and a silent detector over the single selected Atom.
The coverage table varies independently of the other five layers and the charts. -/
def entries (d : Coverage names.Need names.Arrow) : Entries names where
  base := ⟨(), id, Admission.direct fun _ _ => True, fun _ => True⟩
  operations := discrete
  equations := ⟨fun _ => .required, fun _ => ((), ()), fun _ _ => True,
    fun _ _ x y => x = y, fun _ => (), fun _ _ _ => False⟩
  sensors := Sensors.silent Unit names.law
  quantities := ⟨fun _ _ => (), fun _ _ => True, fun _ => True, fun _ _ => ()⟩
  context := ⟨composition, fun _ => inferInstanceAs (CommRing ℤ),
    fun _ => RingHom.id ℤ, fun _ _ => (0 : ℤ)⟩
  extension := fun c => ⟨Bool × Bool, c⟩
  coverage := d
  ring := inferInstanceAs (CommRing ℤ)
  raw := charts
  realization := ⟨fun _ _ _ => True, fun _ _ => True, fun _ _ => True,
    fun _ => id, fun _ => id, fun _ => id⟩

/-- For these primitive values the complete object tests reduce exactly to coverage. -/
theorem entries_valid_iff (d : Coverage names.Need names.Arrow) :
    (entries d).Valid false ↔
      d.Valid composition Declarations.Need.allowPair Declarations.Need.context := by
  refine ⟨fun h => h.coverage, fun hd => ?_⟩
  exact
    { base := ⟨fun a => (Admission.direct_iff (fun _ _ => True) () a).symm, Set.finite_univ⟩
      operations := discrete_valid
      equations := ⟨fun _ _ _ _ _ hy hz => hy.symm.trans hz, fun _ x _ => ⟨x, rfl, rfl⟩⟩
      sensors := Sensors.silent_valid Unit (entries d).equations
      sound := Sensors.silent_sound (entries d).equations discrete.formation.config
        (entries d).Fails
      context := ⟨lawful, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
      coverage := hd
      role := fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      raw := charts_valid
      gluing := fun h => (Bool.false_ne_true h).elim
      realization := ⟨fun _ _ _ _ => trivial, fun _ _ _ => id, fun _ _ => id, fun _ _ => id,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ => rfl⟩ }

/-- The two singleton patches and their meets work in both raw comparison conventions. -/
def twoPatch (m : Mode) : Refined m false Unit where
  basic := ⟨names, entries (coverage ∅ Set.univ), (entries_valid_iff _).mpr coverage_valid⟩
  rule := meet
  valid := overlap_valid ∅ Set.univ

/-- The equation and witness from `allowed` are both required in the complete
record and can be read precisely on pairs of different indices. -/
theorem mixed_only (m : Mode) (n : names.Need) (hn : n.allowPair) :
    (twoPatch m).basic.data.coverage.required cover.root n ∧
    (∀ i, ¬ (twoPatch m).basic.data.coverage.visible (cover.piece i) n) ∧
    ∀ i j, (twoPatch m).basic.data.coverage.visible (cover.pair i j) n ↔ i ≠ j := by
  have hne : n ≠ .context cover.root := by rintro rfl; exact hn
  refine ⟨?_, ?_, ?_⟩
  · rcases (Declarations.Need.allowPair_iff n).mp hn with ⟨i, x, h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact fun i h => hne ((visible_piece_iff ∅ Set.univ n i).mp h).1
  · intro i j
    refine (visible_pair_iff ∅ Set.univ n i j).trans ?_
    exact ⟨fun h => h.elim And.right (fun e => (hne e.1).elim), fun h => Or.inl ⟨hne, h⟩⟩

/-- The reconstructed context composition gives both projection equations at once. -/
theorem twoPatch_lift (m : Mode) {z : names.Ctx} {i j : Bool}
    (l : Arrow z (cover.piece i)) (r : Arrow z (cover.piece j)) :
    ∃! a : Arrow z (cover.pair i j),
      (twoPatch m).basic.data.context.compose.mul a (cover.left i j) = l ∧
      (twoPatch m).basic.data.context.compose.mul a (cover.right i j) = r := by
  letI : ∀ a b, Subsingleton ((twoPatch m).basic.names.Arrow a b) :=
    fun a b => inferInstanceAs (Subsingleton (Arrow a b))
  exact Refined.unique_lift (twoPatch m) (p := cover) rfl l r

/-- Iterating the rule of the complete record computes all triple refinements. -/
theorem twoPatch_triple_iff (m : Mode) (z : names.Ctx) (i j k : Bool) :
    Nonempty (Arrow z ((twoPatch m).rule (cover.root, cover.pair i j, cover.piece k))) ↔
      (z ≤ cover.piece i ∧ z ≤ cover.piece j) ∧ z ≤ cover.piece k :=
  (Refined.triple_iff (twoPatch m) (p := cover) rfl i j k z).symm.trans (triple_iff z i j k)

/-- Reading and assembling preserves all six layers and the entire intersection rule. -/
theorem twoPatch_round_trip (m : Mode) :
    (Refined.rows m false Unit).assemble
      ((Refined.rows m false Unit).assemble.symm (twoPatch m)) = twoPatch m :=
  Equiv.apply_symm_apply _ _

/-- In the reverse direction any checked tables yielding this record have
the same answers, even on triples outside the selected cover. -/
theorem twoPatch_unique_tables (m : Mode) :
    ∃! t : (Refined.rows m false Unit).Data,
      (Refined.rows m false Unit).assemble t = twoPatch m := by
  refine ⟨(Refined.rows m false Unit).assemble.symm (twoPatch m), twoPatch_round_trip m, ?_⟩
  intro t ht
  rw [← ht, Equiv.symm_apply_apply]

/-- Shrinking just the diagonal triples gives another valid six-layer record. -/
def alteredRecord (m : Mode) : Record m false Unit :=
  ⟨names, entries altered, (entries_valid_iff _).mpr altered_valid⟩

/-- The altered record is outside the image of forgetting the common-refinement rule. -/
theorem alteredRecord_no_refinement (m : Mode) :
    ¬ ∃ X : Refined m false Unit, X.basic = alteredRecord m := by
  rintro ⟨X, hX⟩
  have hr : ∃ r, Overlap.Valid X.basic.data.coverage r := ⟨X.rule, X.valid⟩
  rw [hX] at hr
  obtain ⟨r, h⟩ := hr
  exact small_triples_invalid r h

end SHIGURE.Reconstruction.Geometry.Examples.Visibility
