import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathSearch

/-! # Reading a finite search from any tree in Theorem E.6

## Implementation notes

The inputs are the original candidate traversal, tests and fees, and a presentation
by variables. The partial decoder rejects mismatched tags. The presentation laws
refer only to individual candidates and assignments. They require representation
of every passing candidate, agreement of tests and preservation of the fee.
Different assignments may name the same semantic object. This accommodates
repetitions in the primitive traversals of Theorem 23.2.

The proof uses running intersection and local support via `optimize`. It applies
also to comparison tuples with zero cost. For timed paths it identifies the result
in the original fixed path groupoid, including its full sets of morphisms.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SimpleGraph SHIGURE.Observation SHIGURE.TreeOptimization
  SHIGURE.FiniteDetermination.Search

universe a i x b d w wh e eh c ch j q

namespace Decomposition

variable {A : Type a} {P : A → Prop} (e : Enumeration A) (s : Scan P) (c : A → ℚ≥0)
    {I : Type i} [DecidableEq I] [Fintype I] {X : I → Type x}
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    {D : Type d} [Fintype D] (F : D → TreeOptimization.Term X)
    (decode : (∀ k, X k) → Option A)
    (cover : ∀ z, P z → ∃ u, decode u = some z)
    (tests : ∀ u, (∀ d, (F d).test (onSet u (F d).support) = true) ↔
      ∃ z, decode u = some z ∧ P z)
    (fees : ∀ u z, decode u = some z → charge F u = c z)
    {V : Type b} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (r : V) (B : V → Finset I)
    (hr : ∀ k, (G.induce {t | k ∈ B t}).Connected)
    (site : D → V) (hs : ∀ d, (F d).support ⊆ B (site d))

include cover tests fees

/-- Every saved assignment decodes to a winner and each winner is recovered. -/
theorem decoded_iff (z : A) :
    (∃ u ∈ (optimize F hG r B hr site hs).2, decode u = some z) ↔
      z ∈ (solveScan e s c).2 := by
  rw [mem_solveScan_iff_minimal]
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨hp, hm⟩ := (mem_optimize_iff_minimal F hG r B hr site hs u).mp hu
    obtain ⟨w, hw, h⟩ := (tests u).mp ((mem_admissible_iff F u).mp hp)
    have hwz : w = z := Option.some.inj (hw.symm.trans he)
    subst w
    refine ⟨h, ?_⟩
    intro y hy
    obtain ⟨v, hv⟩ := cover y hy
    rw [← fees u z he, ← fees v y hv]
    exact hm v ((mem_admissible_iff F v).mpr ((tests v).mpr ⟨y, hv, hy⟩))
  · rintro ⟨hz, hm⟩
    obtain ⟨u, hu⟩ := cover z hz
    refine ⟨u, (mem_optimize_iff_minimal F hG r B hr site hs u).mpr ⟨?_, ?_⟩, hu⟩
    · exact (mem_admissible_iff F u).mpr ((tests u).mpr ⟨z, hu, hz⟩)
    · intro v hv
      obtain ⟨y, hy, h⟩ := (tests v).mp ((mem_admissible_iff F v).mp hv)
      rw [fees u z hu, fees v y hy]
      exact hm y h

/-- The value computed by any valid decomposition agrees even on the empty family. -/
theorem value_eq :
    (optimize F hG r B hr site hs).1 = (solveScan e s c).1 := by
  by_cases h : (solveScan e s c).1 = ⊤
  · rw [h, optimize_eq_top_iff, Finset.eq_empty_iff_forall_notMem]
    intro u hu
    obtain ⟨z, _, hz⟩ := (tests u).mp ((mem_admissible_iff F u).mp hu)
    exact (solveScan_eq_top_iff e s c).mp h ⟨z, hz⟩
  obtain ⟨z, hz⟩ := (solveScan_nonempty_iff e s c).mpr h
  obtain ⟨u, hu, he⟩ := (decoded_iff e s c F decode cover tests fees hG r B hr site hs z).mpr hz
  rw [← ((mem_optimize_iff F hG r B hr site hs u).mp hu).2, fees u z he]
  exact ((mem_solveScan_iff e s c z).mp hz).2

end Decomposition

namespace Reading

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j} [DecidableEq J] {Q : Type q} [Fintype Q] {S T : E ⥤ W} {n : ℕ}
    {C : Type c} [Category.{ch} C]
    (R : Reading S T C) (pos : J → Fin (n + 1)) (fixed : J → W)
    (allowed : ∀ u v : W, (R.states.obj u ⟶ R.states.obj v) → Prop)
    (legal : R.Paths pos fixed → Prop)
    (complete : ∀ u v f, allowed u v f ↔ ∃ g : u ⟶ v, R.states.map g = f)
    (c : Q → E → ℚ≥0) (pins : Enumeration J) (states : Enumeration W)
    (rules : Enumeration E) (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (s : Scan (fun x : PathTable S T n pos fixed => legal (R.path x)))
    {I : Type i} [DecidableEq I] [Fintype I] {X : I → Type x}
    [∀ k, Fintype (X k)] [∀ k, DecidableEq (X k)]
    {D : Type d} [Fintype D] (F : D → TreeOptimization.Term X)
    (decode : (∀ k, X k) → Option (PathTable S T n pos fixed))
    (cover : ∀ z, legal (R.path z) → ∃ u, decode u = some z)
    (tests : ∀ u, (∀ d, (F d).test (onSet u (F d).support) = true) ↔
      ∃ z, decode u = some z ∧ legal (R.path z))
    (fees : ∀ u z, decode u = some z → charge F u = PathTable.cost c z)
    {V : Type b} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (r : V) (B : V → Finset I)
    (hr : ∀ k, (G.induce {t | k ∈ B t}).Connected)
    (site : D → V) (hs : ∀ d, (F d).support ⊆ B (site d))

include complete pins states rules arrows s cover tests fees

/-- Theorem E.6 for a supplied decomposition. Return exactly the objects of the
optimal full subcategory, computed by local optimization and decoding. -/
theorem decoded_actual_iff (z : R.Paths pos fixed) :
    (∃ u ∈ (optimize F hG r B hr site hs).2,
      ∃ y, decode u = some y ∧ R.path y = z) ↔
    R.family pos fixed allowed legal z ∧
      ∀ y, R.family pos fixed allowed legal y → R.cost pos fixed c z ≤ R.cost pos fixed c y := by
  rw [← R.mem_search_iff pos fixed allowed legal complete c pins states rules arrows s z,
    List.mem_map]
  have h := Decomposition.decoded_iff
    (PathTable.enumerate S T n pos fixed pins states rules arrows)
    s (PathTable.cost c) F decode cover tests fees hG r B hr site hs
  constructor
  · rintro ⟨u, hu, y, hy, he⟩
    exact ⟨y, (h y).mp ⟨u, hu, hy⟩, he⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨u, hu, hd⟩ := (h y).mpr hy
    exact ⟨u, hu, y, hd, he⟩

/-- All ambient arrows between decoded optimal objects are recovered from the
primitive comparison table on any pair of representing tuples. -/
theorem decoded_full (h₀ : ∃ k, pos k = 0)
    (same : ∀ {u v : W}, (u ⟶ v) → (u ⟶ v) → Bool)
    (ok : ∀ {u v : W} (f g : u ⟶ v), same f g = true ↔ R.states.map f = R.states.map g)
    (steps : ∀ u v : E, Enumeration (u ⟶ v))
    (x y : R.Optimal pos fixed allowed legal c) :
    let out := (optimize F hG r B hr site hs).2
    ∃ p ∈ out, ∃ q ∈ out,
      ∃ u v, decode p = some u ∧ decode q = some v ∧
      ∃ hu : R.path u = x.obj, ∃ hv : R.path v = y.obj,
      ∀ f : x ⟶ y, ∃ a, ∃ ha : a ∈ comparisons u v pins same arrows steps,
        R.comparison u v pins same ok arrows steps a ha =
          eqToHom hu ≫ f.hom ≫ eqToHom hv.symm := by
  have h := R.decoded_actual_iff pos fixed allowed legal complete c pins states rules arrows s
    F decode cover tests fees hG r B hr site hs
  obtain ⟨p, hp, u, hpu, hu⟩ := (h x.obj).mpr x.property
  obtain ⟨q, hq, v, hqv, hv⟩ := (h y.obj).mpr y.property
  exact ⟨p, hp, q, hq, u, v, hpu, hqv, hu, hv, fun f =>
    R.comparisons_complete u v pins same ok h₀ arrows steps
      (eqToHom hu ≫ f.hom ≫ eqToHom hv.symm)⟩

end Reading

end SHIGURE.TimedPaths
