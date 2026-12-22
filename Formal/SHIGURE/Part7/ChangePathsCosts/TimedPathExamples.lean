import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathOptimal
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathTwoPoints

/-! # Running the time and comparison tests of Theorem E.6

## Implementation notes

There are two possible names and two arrows for each pair of names.
Both endpoints are fixed at the only vertex. Changing the admissibility
check alone makes the minimum infinite. The identity and transposition
are then tested against the actual fixed identifications of the same
legal path, including the finite comparison traversal.
A second example uses a positive length and a noninvertible rule.
Swapping its source for its target precludes the endpoint comparison.
-/

namespace SHIGURE.TimedPaths.Examples.Zero

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.Observation SHIGURE.FiniteDetermination.Search SHIGURE.TreeOptimization

/-- Both names and the full set of Boolean bijections are available. -/
abbrev States := ModelGroupoid Tagged

/-- No rules are available. State comparisons are read literally. -/
def reader : Reading (noTaggedRules ⋙ source Tagged) (noTaggedRules ⋙ target Tagged) Tagged where
  states := 𝟭 _
  steps := noTaggedRules
  src := Iso.refl _
  tgt := Iso.refl _

/-- The first name is used at both ends. -/
def mark : States := ⟨named false⟩

/-- The two fixed positions coincide at length zero. -/
abbrev Table := PathTable (noTaggedRules ⋙ source Tagged) (noTaggedRules ⋙ target Tagged)
  0 (fun _ : Bool => 0) (fun _ => mark)

/-- The path table with identity identifications at both fixed ends. -/
def point : Table :=
  ⟨fun _ => mark, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun _ => 𝟙 mark⟩

/-- Testing only the family of permitted fixed maps can already change membership. -/
theorem family_pair :
    reader.family _ _ (fun _ _ _ => True) (fun _ => True) (reader.path point) ∧
      ¬ reader.family _ _ (fun _ _ _ => False) (fun _ => True) (reader.path point) :=
  reader.family_accept_reject _ _ point false

/-- The complete traversal of the two external pins. -/
def pins : Enumeration Bool :=
  ⟨[false, true], fun b => by cases b <;> simp⟩

/-- Enumerate both allowed names of the state. -/
def states : Enumeration States := by
  refine ⟨[⟨named false⟩, ⟨named true⟩], ?_⟩
  rintro ⟨b⟩
  change Bool at b
  cases b <;> simp [named]

/-- The empty rule traversal. -/
def rules : Enumeration (Discrete Empty) := ⟨[], fun i => i.as.elim⟩

/-- Forget names but keep the actual map between the two Boolean carriers. -/
abbrev underlying : Tagged ⥤ Type := inducedFunctor (fun _ : Bool => Bool)

/-- Both bijections occur between every pair of names. -/
def arrows (a b : States) : Enumeration (a ⟶ b) := by
  refine ⟨[⟨InducedCategory.isoMk (Iso.refl Bool)⟩, ⟨InducedCategory.isoMk swap⟩], ?_⟩
  intro f
  rw [List.mem_cons, List.mem_singleton]
  rcases bool_iso_cases (underlying.mapIso f.iso) with h | h
  · exact Or.inl (Core.hom_ext (InducedCategory.hom_ext (congrArg Iso.hom h)))
  · exact Or.inr (Core.hom_ext (InducedCategory.hom_ext (congrArg Iso.hom h)))

/-- There are no omitted comparison witnesses between rules. -/
def steps (i j : Discrete Empty) : Enumeration (i ⟶ j) := i.as.elim

/-- Read both entries of the actual forward map. -/
def equal {a b : States} (f g : a ⟶ b) : Bool :=
  decide (f.iso.hom.hom false = g.iso.hom.hom false ∧ f.iso.hom.hom true = g.iso.hom.hom true)

/-- The finite comparison is precisely equality after state realization. -/
theorem equal_iff {a b : States} (f g : a ⟶ b) :
    equal f g = true ↔ reader.states.map f = reader.states.map g := by
  rw [equal, decide_eq_true_iff]
  change _ ↔ f = g
  constructor
  · intro h
    apply Core.hom_ext
    apply InducedCategory.hom_ext
    ext x
    cases x
    · exact h.1
    · exact h.2
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- Each of the two proposed rows uses an actual bijection on the sole vertex. -/
def proposed (b : Bool) : Parts point point :=
  (fun _ => if b then ⟨InducedCategory.isoMk swap⟩ else 𝟙 mark, fun i => i.elim0)

/-- The two pins retain the identity and exclude the transposition. -/
theorem check_pair :
    check point point pins equal (proposed false) = true ∧
      check point point pins equal (proposed true) = false :=
  ⟨rfl, rfl⟩

/-- The actual path equations have precisely these two answers. -/
theorem compatible_pair :
    Compatible (reader.path point) (reader.path point) (reader.candidate point point (proposed false)) ∧
      ¬ Compatible (reader.path point) (reader.path point)
        (reader.candidate point point (proposed true)) := by
  rw [← reader.check_iff_compatible point point pins equal equal_iff,
    ← reader.check_iff_compatible point point pins equal equal_iff]
  exact ⟨check_pair.1, fun h => Bool.false_ne_true (check_pair.2.symm.trans h)⟩

/-- The explicit search returns the accepted arrow and excludes the other one. -/
theorem comparison_pair :
    proposed false ∈ comparisons point point pins equal arrows steps ∧
      proposed true ∉ comparisons point point pins equal arrows steps := by
  rw [mem_comparisons_iff, mem_comparisons_iff]
  exact ⟨check_pair.1, fun h => Bool.false_ne_true (check_pair.2.symm.trans h)⟩

/-- A single admissibility check with an independently chosen outcome. -/
def accept (b : Bool) : Scan (fun _ : Table => b = true) :=
  Scan.test .admissible (fun _ => b) (fun _ => Iff.rfl)

/-- The total cost at this length is the empty sum. -/
def fees : Unit → Discrete Empty → ℚ≥0 := fun _ _ => 0

/-- The very same length and table give a finite answer or infinity according to
the admissibility flag. -/
theorem search_pair :
    (PathTable.search pins states rules arrows (accept true) fees).1 ≠ ⊤ ∧
      (PathTable.search pins states rules arrows (accept false) fees).1 = ⊤ := by
  simp only [ne_eq, PathTable.search, solveScan_eq_top_iff]
  exact ⟨fun h => h ⟨point, trivial⟩, fun h => h.elim fun _ e => Bool.false_ne_true e⟩

/-- The retained names themselves also distinguish the two inputs. -/
theorem saved_pair :
    Nonempty (reader.Saved (fun _ : Bool => 0) (fun _ => mark)
      (fun _ => true = true) fees pins states rules arrows (accept true) (n := 0)) ∧
    IsEmpty (reader.Saved (fun _ : Bool => 0) (fun _ => mark)
      (fun _ => false = true) fees pins states rules arrows (accept false) (n := 0)) := by
  let e := PathTable.enumerate (noTaggedRules ⋙ source Tagged) (noTaggedRules ⋙ target Tagged)
    0 (fun _ : Bool => 0) (fun _ => mark) pins states rules arrows
  obtain ⟨x, hx⟩ := (solveScan_nonempty_iff e (accept true) (PathTable.cost fees)).mpr
    search_pair.1
  refine ⟨⟨⟨x, hx⟩⟩, ⟨?_⟩⟩
  rintro ⟨y, hy⟩
  exact Bool.false_ne_true
    (((mem_solveScan_iff e (accept false) (PathTable.cost fees) y).mp hy).1)

end SHIGURE.TimedPaths.Examples.Zero

namespace SHIGURE.TimedPaths.Examples.One

open CategoryTheory SHIGURE.SemanticChanges

/-- A genuine directed step from the empty carrier to the singleton. -/
def rule : Discrete Unit ⥤ ChangeGroupoid Type :=
  Discrete.functor fun _ => change Type (↾(fun _ : Empty => ()) : Empty ⟶ Unit)

/-- The actual step is noninvertible in the model category. -/
theorem directed : ¬ IsIso (rule.obj ⟨()⟩).of.hom := by
  intro h
  letI := h
  exact Empty.elim (inv (rule.obj ⟨()⟩).of.hom ())

/-- The endpoint comparisons use the two original model carriers. -/
def reader : Reading (rule ⋙ source Type) (rule ⋙ target Type) Type :=
  ⟨𝟭 _, rule, Iso.refl _, Iso.refl _⟩

/-- Prescribing the rule and state functors leaves a real condition on the endpoint
isomorphisms. Replacing just the source by the singleton makes the data inconsistent. -/
theorem endpoints_pair :
    (∃ r : Reading (rule ⋙ source Type) (rule ⋙ target Type) Type,
      r.states = 𝟭 _ ∧ r.steps = rule) ∧
    ¬ ∃ r : Reading (rule ⋙ target Type) (rule ⋙ target Type) Type,
      r.states = 𝟭 _ ∧ r.steps = rule := by
  refine ⟨⟨reader, rfl, rfl⟩, ?_⟩
  rintro ⟨⟨_, _, e, _⟩, rfl, rfl⟩
  exact Empty.elim ((e.hom.app ⟨()⟩).iso.hom ())

/-- There are now two different times and one actual step. -/
def vertex (i : Fin 2) : ModelGroupoid Type :=
  if i = 0 then ⟨Empty⟩ else ⟨Unit⟩

/-- The source and target incidences are explicit, with a separate pin at each time. -/
def row : PathTable (rule ⋙ source Type) (rule ⋙ target Type) 1 id vertex where
  vertex := vertex
  step _ := ⟨()⟩
  src i := by
    rw [Subsingleton.elim i 0]
    exact 𝟙 _
  tgt i := by
    rw [Subsingleton.elim i 0]
    exact 𝟙 _
  pin _ := 𝟙 _

/-- The two endpoint tests are still active on the directed path. -/
theorem directed_pair :
    reader.family id vertex (fun _ _ _ => True) (fun _ => True) (reader.path row) ∧
      ¬ reader.family id vertex (fun _ _ _ => False) (fun _ => True) (reader.path row) :=
  reader.family_accept_reject id vertex row 0

end SHIGURE.TimedPaths.Examples.One
