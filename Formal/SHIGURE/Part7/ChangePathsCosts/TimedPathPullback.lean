import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathComparisons

/-! # Primitive typed comparisons in the actual path pullback (Theorem E.6)

## Implementation notes

The state groupoid W contains the allowed type comparisons. Its realization may
identify two table entries. We therefore test equality of the actual maps of
states, including their theory components. The witnessed step groupoid E keeps
all its comparisons. Its objects can denote noninvertible changes in C.

A comparison in the fixed pullback forces the vertex at time zero by the first
fixed identification. At every later time the preceding target square forces it.
Both formulas are composites of permitted comparisons, so no fullness assumption
on the state realization, and no enumeration of unrelated semantic isomorphisms,
is needed. The fixed positions may repeat and include extra intermediate pins.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges

universe c ch w wh e eh j

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j}

/-- Time-indexed primitive state, step, incidence and fixed tables of E.6. -/
structure PathTable (S T : E ⥤ W) (n : ℕ) (pos : J → Fin (n + 1)) (fixed : J → W) where
  /-- The chosen model table at each time. -/
  vertex : Fin (n + 1) → W
  /-- Each one-step rule including its witness. -/
  step : Fin n → E
  /-- Identification with the rule source. -/
  src (i : Fin n) : vertex i.castSucc ⟶ S.obj (step i)
  /-- Identification with the next time. -/
  tgt (i : Fin n) : T.obj (step i) ⟶ vertex i.succ
  /-- A separate identification at every designated position. -/
  pin (k : J) : vertex (pos k) ⟶ fixed k

/-- The two endpoint naturality isomorphisms of a witnessed step realization.
Theorem 23.2 supplies the typed endpoint tables and their state interpretation. -/
structure Reading (S T : E ⥤ W) (C : Type c) [Category.{ch} C] where
  /-- Read the typed state and all its allowed comparisons. -/
  states : W ⥤ ModelGroupoid C
  /-- Interpret each rule as a genuine semantic change with both comparison legs. -/
  steps : E ⥤ ChangeGroupoid C
  /-- The primitive source agrees with the actual semantic source. -/
  src : S ⋙ states ≅ steps ⋙ source C
  /-- The primitive target agrees with the actual semantic target. -/
  tgt : T ⋙ states ≅ steps ⋙ target C

variable {S T : E ⥤ W} {n : ℕ} {pos : J → Fin (n + 1)} {fixed : J → W}
    {C : Type c} [Category.{ch} C]

/-- Every comparison is first sought among independent vertex and step components. -/
abbrev Parts (x y : PathTable S T n pos fixed) :=
  (∀ i, x.vertex i ⟶ y.vertex i) × (∀ i, x.step i ⟶ y.step i)

namespace Reading

variable (R : Reading S T C)

/-- Interpret the primitive tuple in the iterated two-fiber product, retaining
both endpoint incidences and all the fixed identifications. -/
def path (x : PathTable S T n pos fixed) :
    GeneralFixedPath R.steps n pos (fun k => (R.states.obj (fixed k)).of) :=
  assemble ⟨fun i => (R.states.obj (x.vertex i)).of, x.step,
    fun i => (R.states.map (x.src i) ≫ R.src.hom.app (x.step i)).iso,
    fun i => (R.tgt.inv.app (x.step i) ≫ R.states.map (x.tgt i)).iso,
    fun k => (R.states.map (x.pin k)).iso⟩

/-- Reading the resulting path recovers the supplied semantic tuple exactly. -/
theorem read_path (x : PathTable S T n pos fixed) :
    read (R.path x) =
      ⟨fun i => (R.states.obj (x.vertex i)).of, x.step,
        fun i => (R.states.map (x.src i) ≫ R.src.hom.app (x.step i)).iso,
        fun i => (R.tgt.inv.app (x.step i) ≫ R.states.map (x.tgt i)).iso,
        fun k => (R.states.map (x.pin k)).iso⟩ := rfl

variable (x y : PathTable S T n pos fixed)

/-- Interpret all primitive comparison components before testing the squares. -/
def candidate (a : Parts x y) : ComparisonRows (R.path x) (R.path y) :=
  (fun i => R.states.map (a.1 i), a.2)

/-- The time-zero comparison is forced by the two identifications with the fixed model. -/
theorem lift_at_pin (f : R.path x ⟶ R.path y) (k : J) :
    R.states.map (x.pin k ≫ Groupoid.inv (y.pin k)) = f.fst.vertex (pos k) := by
  apply (cancel_mono (R.states.map (y.pin k))).mp
  rw [← R.states.map_comp, Category.assoc, Groupoid.inv_comp, Category.comp_id]
  apply Core.hom_ext
  exact (generalFixedPath_comparison f k).symm

/-- The preceding witnessed rule and its target incidences determine every later
vertex comparison inside the allowed state groupoid. -/
theorem lift_at_target (f : R.path x ⟶ R.path y) (i : Fin n) :
    R.states.map (Groupoid.inv (x.tgt i) ≫ T.map (f.fst.edge i) ≫ y.tgt i) =
      f.fst.vertex i.succ := by
  let g : x.step i ⟶ y.step i := f.fst.edge i
  have h : (R.steps ⋙ target C).map g ≫ R.tgt.inv.app (y.step i) =
      R.tgt.inv.app (x.step i) ≫ R.states.map (T.map g) := R.tgt.inv.naturality g
  apply (cancel_epi (R.tgt.inv.app (x.step i) ≫ R.states.map (x.tgt i))).mp
  calc
    _ = (R.steps ⋙ target C).map g ≫
        (R.tgt.inv.app (y.step i) ≫ R.states.map (y.tgt i)) := by
      rw [Category.assoc, ← R.states.map_comp, ← Category.assoc (x.tgt i),
        Groupoid.comp_inv, Category.id_comp, R.states.map_comp,
        ← Category.assoc ((R.steps ⋙ target C).map g), h, Category.assoc]
    _ = _ := by
      apply Core.hom_ext
      exact f.fst.target_comm i

/-- Each vertex of an ambient comparison comes from a primitive comparison.
This includes the zero-step case with both identifications at the initial time. -/
theorem lift_vertex (h₀ : ∃ k, pos k = 0) (f : R.path x ⟶ R.path y) (i : Fin (n + 1)) :
    ∃ a : x.vertex i ⟶ y.vertex i, R.states.map a = f.fst.vertex i := by
  cases i using Fin.cases with
  | zero =>
    obtain ⟨k, hk⟩ := h₀
    rw [← hk]
    exact ⟨_, R.lift_at_pin x y f k⟩
  | succ i => exact ⟨_, R.lift_at_target x y f i⟩

/-- Theorem E.6. Every actual comparison between the two named paths is covered by
the independent primitive-variable search, with no choice of an isomorphism class. -/
theorem cover_hom (h₀ : ∃ k, pos k = 0) (f : R.path x ⟶ R.path y) :
    ∃ a : Parts x y, R.candidate x y a = readHom f := by
  obtain ⟨v, hv⟩ := Classical.skolem.mp (R.lift_vertex x y h₀ f)
  exact ⟨(v, f.fst.edge), Prod.ext (funext hv) rfl⟩

end Reading

end SHIGURE.TimedPaths
