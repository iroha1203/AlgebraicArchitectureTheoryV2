import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathSearch
import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathOperations

/-! # Exhausting the actual optimal full groupoid (Theorem E.6)

## Implementation notes

We keep a name for each occurrence of an optimal tuple. This avoids any
choice of a representative when enumerating arrows. The output traverses
the actual objects and also the dependent sum of all their Hom types.
Each Hom traversal is computed from the two given names, including all
automorphisms. The proof of finiteness uses positions in these lists.
Distinct names of the same morphism can be detected using `sameParts`.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.Observation SHIGURE.FiniteDetermination.Search
  SHIGURE.TreeOptimization

universe u v vh c ch w wh e eh j q

/-- A finite list together with a proof of membership for each occurrence. -/
def names {A : Type u} (out : List A) : Enumeration {x // x ∈ out} :=
  ⟨out.attach, List.mem_attach out⟩

/-- Read a traversal through a surjection, preserving the original order. -/
def traverse {A : Type u} {B : Type v} (e : Enumeration A) (f : A → B)
    (h : Function.Surjective f) : Enumeration B :=
  ⟨e.values.map f, fun b => by
    obtain ⟨a, rfl⟩ := h b
    exact List.mem_map_of_mem (e.complete a)⟩

/-- For each pair of names, traverse the actual Hom type. Keep the original objects
as endpoints of the resulting arrows, even when several names denote the same object. -/
def traverseArrows {A : Type u} {B : Type v} [Groupoid.{vh} B] (e : Enumeration A)
    (f : A → B) (h : Function.Surjective f)
    (arrows : ∀ x y, Enumeration (f x ⟶ f y)) : Enumeration (Σ x : B, Σ y : B, x ⟶ y) :=
  traverse (sigma e fun x => sigma e fun y => arrows x y)
    (fun z => ⟨f z.1, f z.2.1, z.2.2⟩) (by
      rintro ⟨x, y, g⟩
      obtain ⟨u, rfl⟩ := h x
      obtain ⟨v, rfl⟩ := h y
      exact ⟨⟨u, v, g⟩, rfl⟩)

namespace Reading

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} {Q : Type q} {S T : E ⥤ W} {n : ℕ}
    {C : Type c} [Category.{ch} C] (R : Reading S T C)
    (pos : J → Fin (n + 1)) (fixed : J → W)
    (allowed : ∀ u v : W, (R.states.obj u ⟶ R.states.obj v) → Prop)
    (legal : R.Paths pos fixed → Prop)
    (complete : ∀ u v f, allowed u v f ↔ ∃ g : u ⟶ v, R.states.map g = f)
    [Fintype Q] (c : Q → E → ℚ≥0)
    [DecidableEq J] (pins : Enumeration J) (states : Enumeration W)
    (rules : Enumeration E) (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (s : Scan (fun x : PathTable S T n pos fixed => legal (R.path x)))

/-- The primitive names retained by the solver, before reading the actual objects. -/
abbrev Saved := {x // x ∈ (PathTable.search pins states rules arrows s c).2}

/-- Each name reads as an object of the optimal full subcategory. -/
def chosen (u : R.Saved pos fixed legal c pins states rules arrows s) :
    R.Optimal pos fixed allowed legal c :=
  ⟨R.path u.val, (R.mem_search_iff pos fixed allowed legal complete c
    pins states rules arrows s _).mp (List.mem_map_of_mem u.property)⟩

/-- There is a retained name for every actual minimizer. -/
theorem chosen_surjective : Function.Surjective
    (R.chosen pos fixed allowed legal complete c pins states rules arrows s) := by
  intro x
  obtain ⟨u, hu, he⟩ := List.mem_map.mp ((R.mem_search_iff pos fixed allowed legal complete c
    pins states rules arrows s _).mpr x.property)
  exact ⟨⟨u, hu⟩, ObjectProperty.FullSubcategory.ext he⟩

/-- A proved traversal of the actual optimal objects. -/
def optimalObjects : Enumeration (R.Optimal pos fixed allowed legal c) :=
  traverse (names (PathTable.search pins states rules arrows s c).2)
    (R.chosen pos fixed allowed legal complete c pins states rules arrows s)
    (R.chosen_surjective pos fixed allowed legal complete c pins states rules arrows s)

include complete in
/-- Infinity exactly detects the empty optimal groupoid, with no default object. -/
theorem optimal_empty_iff :
    IsEmpty (R.Optimal pos fixed allowed legal c) ↔
      (PathTable.search pins states rules arrows s c).1 = ⊤ := by
  constructor
  · intro h
    by_contra he
    obtain ⟨u, hu⟩ := (solveScan_nonempty_iff
      (PathTable.enumerate S T n pos fixed pins states rules arrows) s (PathTable.cost c)).mpr he
    exact h.false (R.chosen pos fixed allowed legal complete c pins states rules arrows s ⟨u, hu⟩)
  · intro h
    have he := (R.search_eq_top_iff pos fixed allowed legal complete c pins states rules arrows s).mp h
    exact ⟨fun x => he ⟨x.obj, x.property.1⟩⟩

variable (h₀ : ∃ k, pos k = 0)
    (same : ∀ {u v : W}, (u ⟶ v) → (u ⟶ v) → Bool)
    (ok : ∀ {u v : W} (f g : u ⟶ v), same f g = true ↔ R.states.map f = R.states.map g)
    (steps : ∀ u v : E, Enumeration (u ⟶ v))

/-- A proved traversal of one full Hom type from the two retained names. -/
def optimalHom (x y : R.Saved pos fixed legal c pins states rules arrows s) :
    Enumeration (R.chosen pos fixed allowed legal complete c pins states rules arrows s x ⟶
      R.chosen pos fixed allowed legal complete c pins states rules arrows s y) :=
  traverse (names (comparisons x.val y.val pins same arrows steps))
    (fun a => ObjectProperty.homMk
      (R.comparison x.val y.val pins same ok arrows steps a.val a.property)) (by
        intro f
        obtain ⟨a, ha, he⟩ :=
          R.comparisons_complete x.val y.val pins same ok h₀ arrows steps f.hom
        exact ⟨⟨a, ha⟩, ObjectProperty.hom_ext _ he⟩)

/-- Theorem E.6. Run the zero-cost solver for every ordered pair, returning all
morphisms of the optimal full groupoid with their actual domains and codomains. -/
def optimalArrows : Enumeration
    (Σ x : R.Optimal pos fixed allowed legal c, Σ y : R.Optimal pos fixed allowed legal c, x ⟶ y) :=
  traverseArrows (names (PathTable.search pins states rules arrows s c).2)
    (R.chosen pos fixed allowed legal complete c pins states rules arrows s)
    (R.chosen_surjective pos fixed allowed legal complete c pins states rules arrows s)
    (R.optimalHom pos fixed allowed legal complete c pins states rules arrows s h₀ same ok steps)

include complete pins states rules arrows s h₀ same ok steps in
/-- Finiteness of the objects and of all comparison arrows combined follows from the
computed lists, including when the allowed path groupoid is empty. -/
theorem finite_groupoid :
    Finite (R.Optimal pos fixed allowed legal c) ∧
      Finite (Σ x : R.Optimal pos fixed allowed legal c,
        Σ y : R.Optimal pos fixed allowed legal c, x ⟶ y) :=
  ⟨Finite.of_surjective _ (index_surjective
      (R.optimalObjects pos fixed allowed legal complete c pins states rules arrows s)),
    Finite.of_surjective _ (index_surjective
      (R.optimalArrows pos fixed allowed legal complete c pins states rules arrows s h₀
        same ok steps))⟩

end Reading

end SHIGURE.TimedPaths
