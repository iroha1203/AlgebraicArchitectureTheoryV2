import Formal.SHIGURE.Part7.LocalReconstruction.GeometryDeclarations
import Formal.SHIGURE.Part7.LocalReconstruction.GeometryIntersections

/-! # Visibility on a two-piece cover (Example 22.2b)

## Implementation notes

The two bits name subsets of a two-point set. Their product order makes
intersection a meet. The two singleton patches have an intersection
distinct from both patches, which repeated copies of one patch could
never test. We vary the extra requirements and the places that see the
root independently, keeping the arrows and all other readings fixed.
-/

noncomputable section

namespace SHIGURE.Reconstruction.Geometry.Examples.Visibility

/-- Inclusions as arrows in the universe of the declared context names. -/
abbrev Arrow (x y : Bool × Bool) := PLift (x ≤ y)

/-- One Atom, one law and one axis suffice to distinguish all five roles. -/
abbrev names : Declarations Unit where
  Source := Unit
  Atom := Unit
  Object := Configuration Unit
  Op c d := PLift (c = d)
  law := ⟨Unit, fun _ => Unit, fun _ => Unit, fun _ => Unit, fun _ => Unit,
    Unit, fun _ => Unit, Unit, Unit, fun _ => Unit⟩
  Ctx := Bool × Bool
  Arrow := Arrow
  Obs _ := ℤ
  Coeff := ℤ
  chart _ := ⟨Unit, fun _ => Unit, id, Unit⟩
  real := ⟨fun _ => Unit, fun _ => Unit, fun _ => Unit⟩

/-- The composition entries for the inclusion order. -/
def composition : Composition names.Arrow :=
  ⟨fun _ => ⟨le_rfl⟩, fun f g => ⟨f.down.trans g.down⟩⟩

/-- The context category equations follow from uniqueness of inclusions. -/
theorem lawful : composition.Valid := by
  constructor <;> intros <;> exact Subsingleton.elim _ _

/-- The two singleton contexts, indexed by their first bit. -/
def patch (i : Bool) : Bool × Bool := (i, !i)

/-- Actual intersection arrows, including the three projections of each triple. -/
def cover : Cover names.Arrow where
  root := ⊤
  Index := Bool
  piece := patch
  pair i j := patch i ⊓ patch j
  triple i j k := patch i ⊓ patch j ⊓ patch k
  inclusion _ := ⟨le_top⟩
  left _ _ := ⟨inf_le_left⟩
  right _ _ := ⟨inf_le_right⟩
  first _ _ _ := ⟨inf_le_left⟩
  outer _ _ _ := ⟨le_inf (inf_le_left.trans inf_le_left) inf_le_right⟩
  last _ _ _ := ⟨le_inf (inf_le_left.trans inf_le_right) inf_le_right⟩

/-- The equation and witness are always required. All readings except
the root are visible exactly at the empty subset. -/
def coverage (extra : Set names.Need) (roots : Set names.Ctx) :
    Coverage names.Need names.Arrow where
  required _ n := n = .equation () () ∨ n = .witness () () ∨ n ∈ extra
  visible c n := (n ≠ .context cover.root ∧ c = ⊥) ∨ (n = .context cover.root ∧ c ∈ roots)
  chosen p := p = cover

/-- The binary intersection table is defined even away from the selected cover. -/
def meet : Overlap.Rule names.Ctx := fun t => t.2.1 ⊓ t.2.2

variable (extra : Set names.Need) (roots : Set names.Ctx)

/-- Changing readings leaves the universal property of every intersection intact. -/
theorem overlap_valid : Overlap.Valid (coverage extra roots) meet where
  lower _ _ _ hx _ :=
    ⟨⟨⟨inf_le_left⟩⟩, ⟨⟨inf_le_right⟩⟩, ⟨⟨inf_le_left.trans hx.down⟩⟩⟩
  lift _ _ _ _ _ _ hx hy := ⟨⟨le_inf hx.down hy.down⟩⟩
  pair p hp := by
    change p = cover at hp
    subst p
    exact fun _ _ => rfl
  triple p hp := by
    change p = cover at hp
    subst p
    exact fun _ _ _ => ⟨⟨le_rfl⟩⟩

/-- On this cover the pair test gives the unique lift with both projection equations. -/
theorem pair_lift {z : names.Ctx} {i j : Bool}
    (l : Arrow z (cover.piece i)) (r : Arrow z (cover.piece j)) :
    ∃! a : Arrow z (cover.pair i j),
      composition.mul a (cover.left i j) = l ∧ composition.mul a (cover.right i j) = r :=
  (overlap_valid ∅ Set.univ).unique_lift composition (p := cover) rfl l r

/-- Every common refinement of three patches factors through the selected triple. -/
theorem triple_iff (z : names.Ctx) (i j k : Bool) :
    Nonempty (Arrow z (cover.triple i j k)) ↔
      (z ≤ cover.piece i ∧ z ≤ cover.piece j) ∧ z ≤ cover.piece k := by
  rw [(overlap_valid ∅ Set.univ).triple_iff composition (p := cover) rfl i j k z]
  exact ⟨fun ⟨a⟩ => ⟨le_inf_iff.mp (le_inf_iff.mp a.down).1, (le_inf_iff.mp a.down).2⟩,
    fun h => ⟨⟨le_inf (le_inf h.1.1 h.1.2) h.2⟩⟩⟩

/-- Neither patch can discharge any of the four non-context roles. -/
theorem visible_piece_iff (n : names.Need) (i : Bool) :
    (coverage extra roots).visible (cover.piece i) n ↔
      n = .context cover.root ∧ cover.piece i ∈ roots := by
  have h : cover.piece i ≠ ⊥ := by cases i <;> decide
  exact ⟨fun p => p.elim (fun q => (h q.2).elim) id, Or.inr⟩

/-- In particular the equation and witness can be read precisely on mixed pairs. -/
theorem visible_pair_iff (n : names.Need) (i j : Bool) :
    (coverage extra roots).visible (cover.pair i j) n ↔
      (n ≠ .context cover.root ∧ i ≠ j) ∨ (n = .context cover.root ∧ cover.pair i j ∈ roots) := by
  have h : cover.pair i j = ⊥ ↔ i ≠ j := by cases i <;> cases j <;> decide
  exact or_congr (and_congr_right fun _ => h) Iff.rfl

/-- Both selected roles pass the actual declaration test for a pair. -/
theorem allowed :
    (.equation () () : names.Need).allowPair ∧ (.witness () () : names.Need).allowPair :=
  ⟨(Declarations.Need.allowPair_iff _).mpr ⟨(), (), Or.inl rfl⟩,
    (Declarations.Need.allowPair_iff _).mpr ⟨(), (), Or.inr rfl⟩⟩

/-- A support or an axis on exactly the same pair still needs a patch. -/
theorem denied :
    ¬ (.support () : names.Need).allowPair ∧ ¬ (.axis () : names.Need).allowPair :=
  ⟨id, id⟩

/-- The exact coverage test separates permission for each extra role from
visibility of the root on every pair, including the diagonal pairs. -/
theorem valid_iff :
    (coverage extra roots).Valid composition Declarations.Need.allowPair
      Declarations.Need.context ↔
      (∀ n ∈ extra, n.allowPair ∨ n = .context cover.root) ∧ ∀ i j, cover.pair i j ∈ roots := by
  constructor
  · intro h
    obtain ⟨_, hr, hb⟩ := h cover rfl
    constructor
    · intro n hn
      rcases hr n (Or.inr (Or.inr hn)) with ⟨i, hi⟩ | ⟨hp, _⟩
      · exact Or.inr ((visible_piece_iff extra roots n i).mp hi).1
      · exact Or.inl hp
    · intro i j
      exact (hb i j).elim (fun e => (e.1 rfl).elim) And.right
  · rintro ⟨hr, hb⟩ p hp
    change p = cover at hp
    subst p
    refine ⟨?_, ?_, fun i j => Or.inr ⟨rfl, hb i j⟩⟩
    · constructor <;> intros <;> exact Subsingleton.elim _ _
    · intro n hn
      have role : n.allowPair ∨ n = .context cover.root := by
        rcases hn with rfl | rfl | he
        · exact Or.inl allowed.1
        · exact Or.inl allowed.2
        · exact hr n he
      rcases role with ha | rfl
      · have hne : n ≠ .context cover.root := by rintro rfl; exact ha
        exact Or.inr ⟨ha, false, true,
          (visible_pair_iff extra roots n false true).mpr (Or.inl ⟨hne, Bool.false_ne_true⟩)⟩
      · exact Or.inl ⟨false, Or.inr ⟨rfl, hb false false⟩⟩

/-- The two required readings are both discharged by the genuine mixed overlap. -/
theorem coverage_valid :
    (coverage ∅ Set.univ).Valid composition Declarations.Need.allowPair
      Declarations.Need.context :=
  (valid_iff _ _).mpr ⟨fun _ h => h.elim, fun _ _ => Set.mem_univ _⟩

/-- Adding support alone fails despite unchanged visibility on the mixed pair. -/
theorem support_invalid :
    ¬ (coverage {.support ()} Set.univ).Valid composition Declarations.Need.allowPair
      Declarations.Need.context := by
  intro h
  exact ((valid_iff _ _).mp h).1 (.support ()) rfl |>.elim denied.1 (by intro e; cases e)

/-- Adding an axis alone fails on the same diagram and the same readings. -/
theorem axis_invalid :
    ¬ (coverage {.axis ()} Set.univ).Valid composition Declarations.Need.allowPair
      Declarations.Need.context := by
  intro h
  exact ((valid_iff _ _).mp h).1 (.axis ()) rfl |>.elim denied.2 (by intro e; cases e)

/-- Hiding the root only at the mixed intersection spoils coverage even
with both required readings still available there. -/
theorem hidden_root_invalid :
    ¬ (coverage ∅ {⊥}ᶜ).Valid composition Declarations.Need.allowPair
      Declarations.Need.context := by
  intro h
  exact ((valid_iff _ _).mp h).2 false true rfl

/-- Forcing every triple to be empty shrinks the diagonal triples alone. -/
def smallTriples : Cover names.Arrow :=
  { cover with
    triple := fun _ _ _ => ⊥
    first := fun _ _ _ => ⟨bot_le⟩
    outer := fun _ _ _ => ⟨bot_le⟩
    last := fun _ _ _ => ⟨bot_le⟩ }

/-- The same visibility table now selects the diagram with smaller triples. -/
def altered : Coverage names.Need names.Arrow :=
  { coverage ∅ Set.univ with chosen := fun p => p = smallTriples }

/-- Even with the smaller triples all four faces commute and all readings pass. -/
theorem altered_valid :
    altered.Valid composition Declarations.Need.allowPair Declarations.Need.context := by
  intro p hp
  change p = smallTriples at hp
  subst p
  refine ⟨?_, (coverage_valid cover rfl).2⟩
  constructor <;> intros <;> exact Subsingleton.elim _ _

/-- No overlap table can realize the smaller diagonal triple. Its singleton
patch is a common refinement that cannot map to the empty subset. -/
theorem small_triples_invalid (m : Overlap.Rule names.Ctx) : ¬ Overlap.Valid altered m := by
  intro h
  obtain ⟨a⟩ := h.lift cover.root (cover.pair false false) (patch false) (patch false)
    ⟨le_top⟩ ⟨le_top⟩ ⟨le_inf le_rfl le_rfl⟩ ⟨le_rfl⟩
  obtain ⟨b⟩ := h.triple smallTriples rfl false false false
  exact (show ¬ patch false ≤ (⊥ : names.Ctx) by decide) (a.down.trans b.down)

end SHIGURE.Reconstruction.Geometry.Examples.Visibility
