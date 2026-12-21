import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Combinatorics.Quiver.Path.Weight
import Mathlib.Combinatorics.Quiver.Subquiver
import Mathlib.Data.FinEnum
import Mathlib.Data.List.MinMax
import Mathlib.Data.NNRat.Order

/-! # Finite change graphs and all optimal words (Theorem E.5)

## Implementation notes

An admissible one-step change is an arrow of the given quiver. A word is a
`Quiver.Path`, keeping parallel arrows distinct. We compute its cost by
structural recursion with fixed source so concrete examples reduce in the
kernel. The result agrees with the irreducible `Path.addWeight` over the
nonnegative rationals. The peak includes both endpoints.

The input enumerations `FinEnum` give executable lists of the states and each
family of parallel arrows. Their order only resolves ties when returning a
single path. We minimize the peak over simple paths directly. Each such peak
is an attained vertex resource, so this scans exactly the relevant thresholds
without needing a separate reachability test for every vertex resource.
After fixing that threshold we minimize cost. Cycle deletion justifies both
finite searches. Only the two searches bound length. The output graph uses
all arrows satisfying the distance equality, including loops of cost zero.
-/

namespace SHIGURE.FiniteGraphOptimization

open Quiver

universe u v

/-- The primitive data of Theorem E.5 on the states and allowed changes. -/
@[ext] structure Labels (S : Type u) [Quiver.{v} S] where
  /-- Resource charged at a state, including the initial state. -/
  resource : S → ℕ
  /-- Width charged separately for each occurrence of a change. -/
  width : Labelling S ℕ
  /-- The cost of a change. Nonnegativity permits deletion of cycles. -/
  fee : Labelling S ℚ≥0

namespace Labels

variable {S : Type u} [Quiver.{v} S] (g : Labels S) {a b c : S}

/-- Theorem E.5 uses the largest edge width, zero for the empty word. -/
def widthMax {a : S} : ∀ {b : S}, Path a b → ℕ
  | _, .nil => 0
  | _, .cons p e => max (widthMax p) (g.width e)

/-- Theorem E.5 uses the largest resource at any visited state. -/
def peak {a : S} : ∀ {b : S}, Path a b → ℕ
  | _, .nil => g.resource a
  | b, .cons p _ => max (peak p) (g.resource b)

/-- The additive weight in Theorem E.5 is the sum of the fees of the word. -/
def cost {a : S} : ∀ {b : S}, Path a b → ℚ≥0
  | _, .nil => 0
  | _, .cons p e => cost p + g.fee e

section Enumeration

variable [FinEnum S]

/-- The empty path contributes a candidate exactly for equal endpoints. -/
private def emptyPaths (a b : S) : List (Path a b) :=
  if h : a = b then [h ▸ (Path.nil : Path a a)] else []

variable [∀ s t : S, FinEnum (s ⟶ t)]

/-- Enumerate through the final edge to preserve all parallel choices. -/
def boundedPaths (a : S) : (n : ℕ) → (b : S) → List (Path a b)
  | 0, b => emptyPaths a b
  | n + 1, b => emptyPaths a b ++ (FinEnum.toList S).flatMap fun s =>
      (boundedPaths a n s).flatMap fun p =>
        (FinEnum.toList (s ⟶ b)).map fun e => p.cons e

/-- Theorem E.5. Simple width-admissible paths have at most `|S| - 1` arrows. -/
def candidates (a b : S) (w : ℕ) : List (Path a b) :=
  (boundedPaths a (FinEnum.card S - 1) b).filter fun p =>
    decide (p.vertices.Nodup ∧ g.widthMax p ≤ w)

/-- First pass of Theorem E.5. Select a path attaining the least peak. -/
def leastPeakPath (a b : S) (w : ℕ) : Option (Path a b) :=
  (g.candidates a b w).argmin g.peak

/-- Second pass and distance subroutine, with an explicit resource limit. -/
def shortest (a b : S) (w ρ : ℕ) : Option (Path a b) :=
  ((g.candidates a b w).filter fun p => decide (g.peak p ≤ ρ)).argmin g.cost

/-- Theorem E.5. Absence represents infinite distance in the restricted graph. -/
def distance (a b : S) (w ρ : ℕ) : Option ℚ≥0 :=
  (g.shortest a b w ρ).map g.cost

/-- Theorem E.5. The two passes return one path or detect unreachability. -/
def solve (a b : S) (w : ℕ) : Option (Path a b) :=
  (g.leastPeakPath a b w).bind fun p => g.shortest a b w (g.peak p)

/-- Theorem E.5. Compute both values and their common attaining word. -/
def result (a b : S) (w : ℕ) : Option (ℕ × ℚ≥0 × Path a b) :=
  (g.solve a b w).map fun p => (g.peak p, g.cost p, p)

/-- Theorem E.5. Keep exactly the width-admissible arrows whose two finite
distances and fee add up to the optimum. Each arrow family is a finite set. -/
def kept (a b : S) (w ρ : ℕ) (d : ℚ≥0) (s t : S) : Finset (s ⟶ t) :=
  Finset.univ.filter fun e =>
    g.width e ≤ w ∧
    ((g.distance a s w ρ).bind fun x =>
      (g.distance t b w ρ).map fun y => x + g.fee e + y) = some d

end Enumeration

/-- Theorem E.5 first induces the original multigraph on exactly the states
at or below the threshold. A separate quiver value leaves other subtypes untouched. -/
def induced (ρ : ℕ) : Quiver {s // g.resource s ≤ ρ} :=
  ⟨fun s t => s.val ⟶ t.val⟩

section Generator

variable [FinEnum S] [∀ s t : S, FinEnum (s ⟶ t)]
variable (a b : S) (w ρ : ℕ) (d : ℚ≥0)

/-- Theorem E.5. The generator is the wide subquiver of the resource-induced
quiver with the retained arrows. Its paths can have arbitrary length. -/
def generator : @WideSubquiver _ (g.induced ρ) :=
  fun s t => {e | e ∈ g.kept a b w ρ d s.val t.val}

/-- Theorem E.5. The executable output contains the threshold and a finite
set of retained changes for every pair of surviving states. -/
def edgeTable :
    Option (Σ r : ℕ, (s t : {s // g.resource s ≤ r}) → Finset (s.val ⟶ t.val)) :=
  (g.result a b w).map fun x =>
    ⟨x.1, fun s t => g.kept a b w x.1 x.2.1 s.val t.val⟩

/-- Theorem E.5. Read the computed table as a directed multigraph.
No distances or optimum are inputs. -/
def optimalGraph : Option (Σ r : ℕ, @WideSubquiver _ (g.induced r)) :=
  (g.edgeTable a b w).map fun x => ⟨x.1, fun s t => {e | e ∈ x.2 s t}⟩

/-- Executable enumeration of the states of the generator of Theorem E.5. -/
def generatorStates : FinEnum (g.generator a b w ρ d) :=
  inferInstanceAs (FinEnum {s // g.resource s ≤ ρ})

/-- Executable enumeration of every parallel family in the generator. -/
def generatorArrows (s t : g.generator a b w ρ d) : FinEnum (s ⟶ t) :=
  inferInstanceAs (FinEnum {e // e ∈ g.kept a b w ρ d s.val t.val})

/-- Reuse an original state after checking its resource bound. -/
def vertex {s : S} (h : g.resource s ≤ ρ) : g.generator a b w ρ d :=
  ⟨s, h⟩

/-- Read each retained arrow as its original change. The prefunctor acts
on entire words via `Prefunctor.mapPath`, retaining their order. -/
def inclusion : g.generator a b w ρ d ⥤q S where
  obj s := s.val
  map e := e.val

end Generator

/-! ## Path estimates for the finite searches -/

/-- Every finite type admits the input format used by Theorem E.5.
An actual enumeration is computational data used to resolve ties. -/
theorem finite_iff_enumerable (α : Type*) : Finite α ↔ Nonempty (FinEnum α) := by
  constructor
  · intro h
    letI := Fintype.ofFinite α
    exact ⟨FinEnum.ofEquiv (Fin (Fintype.card α)) (Fintype.equivFin α)⟩
  · rintro ⟨h⟩
    exact Finite.of_injective (FinEnum.equiv (α := α)) FinEnum.equiv.injective

/-- Compute the width of a nonempty path from the previous maximum. -/
theorem widthMax_cons (p : Path a b) (e : b ⟶ c) :
    g.widthMax (p.cons e) = max (g.widthMax p) (g.width e) := rfl

/-- Compute the peak, including the new terminal resource. -/
theorem peak_cons (p : Path a b) (e : b ⟶ c) :
    g.peak (p.cons e) = max (g.peak p) (g.resource c) := rfl

/-- Add the fee of the new edge to the total. -/
theorem cost_cons (p : Path a b) (e : b ⟶ c) :
    g.cost (p.cons e) = g.cost p + g.fee e := rfl

/-- Theorem E.5 uses exactly mathlib's additive weight on each path. -/
theorem cost_eq_addWeight (p : Path a b) :
    g.cost p = p.addWeight (fun {_ _} e => g.fee e) := by
  induction p with
  | nil => rw [Path.addWeight_nil]; rfl
  | cons p e ih => rw [cost_cons, Path.addWeight_cons, ih]

/-- The resource test enforces the induced-state restriction at every vertex. -/
theorem peak_le_iff (p : Path a b) (ρ : ℕ) :
    g.peak p ≤ ρ ↔ ∀ s ∈ p.vertices, g.resource s ≤ ρ := by
  induction p with
  | nil => simp [peak]
  | cons p e ih =>
    simp only [peak_cons, max_le_iff, ih, Path.mem_vertices_cons, or_imp,
      forall_and, forall_eq]

/-- Each tested peak belongs to the finite set of input resources. -/
theorem peak_attained (p : Path a b) :
    ∃ s ∈ p.vertices, g.resource s = g.peak p := by
  induction p with
  | nil => exact ⟨a, Path.start_mem_vertices _, rfl⟩
  | @cons b c p e ih =>
    rcases le_total (g.peak p) (g.resource c) with h | h
    · exact ⟨c, Path.end_mem_vertices _, (max_eq_right h).symm⟩
    · obtain ⟨s, hs, he⟩ := ih
      exact ⟨s, (Path.mem_vertices_cons p e).mpr (.inl hs), he.trans (max_eq_left h).symm⟩

/-- The resource at the initial vertex contributes even for the empty path. -/
theorem start_le_peak (p : Path a b) : g.resource a ≤ g.peak p :=
  (g.peak_le_iff p _).mp le_rfl _ p.start_mem_vertices

/-- The terminal vertex is included in every peak computation. -/
theorem end_le_peak (p : Path a b) : g.resource b ≤ g.peak p :=
  (g.peak_le_iff p _).mp le_rfl _ p.end_mem_vertices

/-- Splitting a word preserves the maximum of the edge widths. -/
theorem widthMax_comp (p : Path a b) (q : Path b c) :
    g.widthMax (p.comp q) = max (g.widthMax p) (g.widthMax q) := by
  induction q with
  | nil => exact (max_eq_left (Nat.zero_le _)).symm
  | cons q e ih =>
    rw [Path.comp_cons, widthMax_cons, ih, widthMax_cons, max_assoc]

/-- Theorem E.5. The width test deletes exactly the offending arrows.
Each occurrence is specified by a prefix and suffix in the original quiver. -/
theorem widthMax_le_iff (p : Path a b) (w : ℕ) :
    g.widthMax p ≤ w ↔
      ∀ {s t : S} (u : Path a s) (e : s ⟶ t) (v : Path t b),
        p = (u.cons e).comp v → g.width e ≤ w := by
  constructor
  · rintro hp s t u e v rfl
    rw [widthMax_comp, widthMax_cons] at hp
    exact (max_le_iff.mp (max_le_iff.mp hp).1).2
  · intro hp
    induction p with
    | nil => exact Nat.zero_le _
    | cons p e ih =>
      refine max_le (ih ?_) (hp p e .nil rfl)
      intro s t u f v h
      exact hp u f (v.cons e) (by rw [h]; rfl)

/-- The repeated joint vertex in a concatenation contributes the same resource. -/
theorem peak_comp (p : Path a b) (q : Path b c) :
    g.peak (p.comp q) = max (g.peak p) (g.peak q) := by
  induction q with
  | nil => exact (max_eq_left (g.end_le_peak p)).symm
  | cons q e ih => rw [Path.comp_cons, peak_cons, ih, peak_cons, max_assoc]

/-- Costs add exactly across the cut, by the mathlib weight formula. -/
theorem cost_comp (p : Path a b) (q : Path b c) :
    g.cost (p.comp q) = g.cost p + g.cost q := by
  rw [cost_eq_addWeight, Path.addWeight_comp, cost_eq_addWeight, cost_eq_addWeight]

/-- Simplicity of a path implies simplicity of each prefix. -/
private theorem nodup_prefix (p : Path a b) (q : Path b c)
    (h : (p.comp q).vertices.Nodup) : p.vertices.Nodup := by
  induction q with
  | nil => exact h
  | cons q e ih => exact ih ((List.nodup_concat _ _).mp h).2

/-- Theorem E.5, cycle deletion. If the new last vertex already occurs in
the simplified prefix, stop at that occurrence. Nonnegativity is used when
discarding the suffix and the final edge. -/
theorem exists_simple (p : Path a b) :
    ∃ q : Path a b, q.vertices.Nodup ∧ g.widthMax q ≤ g.widthMax p ∧
      g.peak q ≤ g.peak p ∧ g.cost q ≤ g.cost p := by
  induction p with
  | nil => exact ⟨.nil, List.nodup_singleton _, le_rfl, le_rfl, le_rfl⟩
  | @cons b c p e ih =>
    obtain ⟨q, hn, hw, hr, hc⟩ := ih
    by_cases h : c ∈ q.vertices
    · obtain ⟨u, v, rfl⟩ := q.exists_eq_comp_of_mem_vertices h
      rw [widthMax_comp] at hw
      rw [peak_comp] at hr
      rw [cost_comp] at hc
      refine ⟨u, nodup_prefix u v hn, ?_, ?_, ?_⟩
      · exact (le_max_left _ _).trans (hw.trans (le_max_left _ _))
      · exact (le_max_left _ _).trans (hr.trans (le_max_left _ _))
      · exact le_self_add.trans (hc.trans le_self_add)
    · exact ⟨q.cons e, (List.nodup_concat _ _).mpr ⟨h, hn⟩,
        max_le_max hw le_rfl, max_le_max hr le_rfl, add_le_add hc le_rfl⟩

section Search

variable [FinEnum S]

/-- Empty input to the recursion has exactly the zero-length words. -/
private theorem mem_emptyPaths (p : Path a b) :
    p ∈ emptyPaths a b ↔ p.length = 0 := by
  cases p with
  | nil => simp [emptyPaths]
  | cons p e =>
    by_cases h : a = b
    · subst b
      simp [emptyPaths, Path.cons_ne_nil]
    · simp [emptyPaths, h]

variable [∀ s t : S, FinEnum (s ⟶ t)]

/-- The finite enumeration is sound and complete for every length bound. -/
theorem mem_boundedPaths (p : Path a b) (n : ℕ) :
    p ∈ boundedPaths a n b ↔ p.length ≤ n := by
  induction n generalizing b with
  | zero => rw [boundedPaths, mem_emptyPaths, Nat.le_zero]
  | succ n ih =>
    rw [boundedPaths, List.mem_append, mem_emptyPaths]
    constructor
    · rintro (h | h)
      · exact h.le.trans (Nat.zero_le _)
      obtain ⟨s, _, hs⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp hs
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp he
      exact Nat.succ_le_succ ((ih q).mp hq)
    · intro h
      cases p with
      | nil => exact .inl rfl
      | @cons s b p e =>
        exact .inr (List.mem_flatMap.mpr ⟨s, FinEnum.mem_toList _,
          List.mem_flatMap.mpr ⟨p, (ih p).mpr (Nat.le_of_succ_le_succ h),
            List.mem_map.mpr ⟨e, FinEnum.mem_toList _, rfl⟩⟩⟩)

omit [∀ s t : S, FinEnum (s ⟶ t)] in
/-- Theorem E.5. Counting all visited vertices gives the sharp search bound. -/
theorem simple_length_le (p : Path a b) (h : p.vertices.Nodup) :
    p.length ≤ FinEnum.card S - 1 := by
  have hn := h.length_le_card
  rw [Path.vertices_length] at hn
  rw [FinEnum.card_eq_fintypeCard]
  exact Nat.le_sub_one_of_lt hn

variable {w ρ : ℕ} {d : ℚ≥0}

/-- Only simplicity and the width cap matter for membership in the first pass. -/
theorem mem_candidates (p : Path a b) :
    p ∈ g.candidates a b w ↔ p.vertices.Nodup ∧ g.widthMax p ≤ w := by
  rw [candidates, List.mem_filter, decide_eq_true_eq, mem_boundedPaths]
  exact ⟨And.right, fun h => ⟨simple_length_le p h.1, h⟩⟩

/-- For unrestricted paths, cycle deletion supplies a representative in the
finite search with no larger peak or cost. -/
private theorem candidate_le (p : Path a b) (hw : g.widthMax p ≤ w) :
    ∃ q ∈ g.candidates a b w, g.peak q ≤ g.peak p ∧ g.cost q ≤ g.cost p := by
  obtain ⟨q, hn, hq, hr, hc⟩ := g.exists_simple p
  exact ⟨q, (g.mem_candidates q).mpr ⟨hn, hq.trans hw⟩, hr, hc⟩

/-- Failure of the first pass means there is no width-admissible word of any length. -/
theorem leastPeakPath_eq_none_iff :
    g.leastPeakPath a b w = none ↔ ¬ ∃ p : Path a b, g.widthMax p ≤ w := by
  rw [leastPeakPath, List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨p, hw⟩
    obtain ⟨q, hq, _⟩ := g.candidate_le p hw
    exact h q hq
  · exact fun h p hp => h ⟨p, ((g.mem_candidates p).mp hp).2⟩

/-- Theorem E.5. The first pass minimizes the peak over all feasible words. -/
theorem leastPeakPath_spec {p : Path a b} (h : g.leastPeakPath a b w = some p) :
    g.widthMax p ≤ w ∧ ∀ q : Path a b, g.widthMax q ≤ w → g.peak p ≤ g.peak q := by
  have hm : p ∈ (g.candidates a b w).argmin g.peak := h
  refine ⟨((g.mem_candidates p).mp (List.argmin_mem hm)).2, ?_⟩
  intro q hw
  obtain ⟨r, hr, hle, _⟩ := g.candidate_le q hw
  exact (List.le_of_mem_argmin hr hm).trans hle

/-- Failure of the second pass decides non-reachability at a fixed threshold. -/
theorem shortest_eq_none_iff :
    g.shortest a b w ρ = none ↔
      ¬ ∃ p : Path a b, g.widthMax p ≤ w ∧ g.peak p ≤ ρ := by
  rw [shortest, List.argmin_eq_none, List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro h ⟨p, hw, hp⟩
    obtain ⟨q, hq, hr, _⟩ := g.candidate_le p hw
    exact h q (List.mem_filter.mpr ⟨hq, decide_eq_true (hr.trans hp)⟩)
  · intro h p hp
    obtain ⟨hw, hr⟩ := List.mem_filter.mp hp
    exact h ⟨p, ((g.mem_candidates p).mp hw).2, of_decide_eq_true hr⟩

/-- Theorem E.5. The second pass returns a simple path minimizing cost among
all paths meeting both bounds, even when cycles have cost zero. -/
theorem shortest_spec {p : Path a b} (h : g.shortest a b w ρ = some p) :
    p.vertices.Nodup ∧ g.widthMax p ≤ w ∧ g.peak p ≤ ρ ∧
    ∀ q : Path a b, g.widthMax q ≤ w → g.peak q ≤ ρ → g.cost p ≤ g.cost q := by
  have hm : p ∈ ((g.candidates a b w).filter fun q =>
      decide (g.peak q ≤ ρ)).argmin g.cost := h
  obtain ⟨hp, hr⟩ := List.mem_filter.mp (List.argmin_mem hm)
  obtain ⟨hn, hw⟩ := (g.mem_candidates p).mp hp
  refine ⟨hn, hw, of_decide_eq_true hr, ?_⟩
  intro q hqw hqr
  obtain ⟨r, hmem, hle, hc⟩ := g.candidate_le q hqw
  exact (List.le_of_mem_argmin
    (List.mem_filter.mpr ⟨hmem, decide_eq_true (hle.trans hqr)⟩) hm).trans hc

/-- Theorem E.5. Infinite distance means non-reachability after both restrictions. -/
theorem distance_eq_none_iff :
    g.distance a b w ρ = none ↔
      ¬ ∃ p : Path a b, g.widthMax p ≤ w ∧ g.peak p ≤ ρ := by
  rw [distance, Option.map_eq_none_iff, shortest_eq_none_iff]

/-- Theorem E.5. A finite distance is characterized by attainment and a
lower bound for every path in the restricted graph. -/
theorem distance_eq_some_iff :
    g.distance a b w ρ = some d ↔
      (∃ p : Path a b, g.widthMax p ≤ w ∧ g.peak p ≤ ρ ∧ g.cost p = d) ∧
      ∀ q : Path a b, g.widthMax q ≤ w → g.peak q ≤ ρ → d ≤ g.cost q := by
  rw [distance, Option.map_eq_some_iff]
  constructor
  · rintro ⟨p, h, rfl⟩
    obtain ⟨_, hw, hr, hmin⟩ := g.shortest_spec h
    exact ⟨⟨p, hw, hr, rfl⟩, hmin⟩
  · rintro ⟨⟨p, hw, hr, rfl⟩, hmin⟩
    cases h : g.shortest a b w ρ with
    | none => exact ((g.shortest_eq_none_iff.mp h) ⟨p, hw, hr⟩).elim
    | some q =>
      obtain ⟨_, hqw, hqr, hq⟩ := g.shortest_spec h
      exact ⟨q, rfl, le_antisymm (hq p hw hr) (hmin q hqw hqr)⟩

/-- A vertex in the restricted graph has distance zero to itself. -/
theorem distance_self (a : S) (w : ℕ) (ha : g.resource a ≤ ρ) :
    g.distance a a w ρ = some 0 := by
  refine g.distance_eq_some_iff.mpr ⟨⟨.nil, Nat.zero_le _, ha, rfl⟩, ?_⟩
  exact fun _ _ _ => bot_le

/-- Theorem E.5. The first pass always supplies a feasible threshold for
the second. Thus the solver fails exactly for width-unreachable endpoints. -/
theorem solve_eq_none_iff :
    g.solve a b w = none ↔ ¬ ∃ p : Path a b, g.widthMax p ≤ w := by
  rw [solve]
  cases h : g.leastPeakPath a b w with
  | none => exact iff_of_true rfl (g.leastPeakPath_eq_none_iff.mp h)
  | some p =>
    have hw := (g.leastPeakPath_spec h).1
    exact ⟨fun hn => ((g.shortest_eq_none_iff.mp hn) ⟨p, hw, le_rfl⟩).elim,
      fun hn => (hn ⟨p, hw⟩).elim⟩

/-- Theorem E.5. Both passes are exact for unrestricted input words, and
the path returned by the second pass attains the first pass's peak. -/
theorem solve_spec {p : Path a b} (h : g.solve a b w = some p) :
    p.vertices.Nodup ∧ g.widthMax p ≤ w ∧
    (∀ q : Path a b, g.widthMax q ≤ w → g.peak p ≤ g.peak q) ∧
    g.distance a b w (g.peak p) = some (g.cost p) := by
  obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hmin⟩ := g.leastPeakPath_spec hr
  obtain ⟨hn, hw, hle, _⟩ := g.shortest_spec hp
  have eq := le_antisymm (hmin p hw) hle
  rw [eq] at hp hmin
  exact ⟨hn, hw, hmin, Option.map_eq_some_iff.mpr ⟨p, hp, rfl⟩⟩

/-- Theorem E.5. Non-reachability is detected at the output, before any
graph or optimum needs to be supplied. -/
theorem result_eq_none_iff :
    g.result a b w = none ↔ ¬ ∃ p : Path a b, g.widthMax p ≤ w := by
  rw [result, Option.map_eq_none_iff, solve_eq_none_iff]

/-- At coincident endpoints the selected simple path is necessarily empty.
It still charges the initial state's resource in Theorem E.5. -/
theorem result_self (a : S) (w : ℕ) :
    g.result a a w = some (g.resource a, 0, Path.nil) := by
  rw [result]
  cases h : g.solve a a w with
  | none => exact (g.solve_eq_none_iff.mp h ⟨.nil, Nat.zero_le _⟩).elim
  | some p =>
    have hn := (g.solve_spec h).1
    cases p with
    | nil => rfl
    | cons p e => exact ((List.nodup_concat _ _).mp hn).1 p.start_mem_vertices |>.elim

/-- The finite generator is absent exactly when width makes the query impossible. -/
theorem optimalGraph_eq_none_iff :
    g.optimalGraph a b w = none ↔ ¬ ∃ p : Path a b, g.widthMax p ≤ w := by
  rw [optimalGraph, Option.map_eq_none_iff, edgeTable, Option.map_eq_none_iff, result_eq_none_iff]

/-- Theorem E.5. Read the width test and the two finite distances directly
from the computed set of retained parallel edges. -/
theorem mem_kept_iff {s t : S} (e : s ⟶ t) :
    e ∈ g.kept a b w ρ d s t ↔
      g.width e ≤ w ∧ ∃ x y : ℚ≥0, g.distance a s w ρ = some x ∧
        g.distance t b w ρ = some y ∧ x + g.fee e + y = d := by
  simp only [kept, Finset.mem_filter, Finset.mem_univ, true_and, Option.bind_eq_some_iff,
    Option.map_eq_some_iff]
  exact and_congr_right fun _ =>
    ⟨fun ⟨x, hx, y, hy, he⟩ => ⟨x, y, hx, hy, he⟩,
      fun ⟨x, y, hx, hy, he⟩ => ⟨x, hx, y, hy, he⟩⟩

/-! ## Distance equality and all optimal words -/

/-- Theorem E.5, prefix and suffix replacement. Any cheaper substitute for
one part of an optimal concatenation would lower its total cost. -/
theorem distance_split (p : Path a b) (q : Path b c)
    (hd : g.distance a c w ρ = some d)
    (hpw : g.widthMax p ≤ w) (hpr : g.peak p ≤ ρ)
    (hqw : g.widthMax q ≤ w) (hqr : g.peak q ≤ ρ)
    (he : g.cost p + g.cost q = d) :
    g.distance a b w ρ = some (g.cost p) ∧ g.distance b c w ρ = some (g.cost q) := by
  have hlo := (g.distance_eq_some_iff.mp hd).2
  constructor
  · refine g.distance_eq_some_iff.mpr ⟨⟨p, hpw, hpr, rfl⟩, ?_⟩
    intro p' hw hr
    apply (add_le_add_iff_right (g.cost q)).mp
    rw [he, ← cost_comp]
    exact hlo (p'.comp q) (by rw [widthMax_comp]; exact max_le hw hqw)
      (by rw [peak_comp]; exact max_le hr hqr)
  · refine g.distance_eq_some_iff.mpr ⟨⟨q, hqw, hqr, rfl⟩, ?_⟩
    intro q' hw hr
    apply (add_le_add_iff_left (g.cost p)).mp
    rw [he, ← cost_comp]
    exact hlo (p.comp q') (by rw [widthMax_comp]; exact max_le hpw hw)
      (by rw [peak_comp]; exact max_le hpr hr)

/-- Theorem E.5. A retained edge increases the forward distance by exactly
its own fee. Concatenate shortest paths on both sides to test the prefix. -/
theorem distance_cons_of_mem_kept {s t : S} (e : s ⟶ t)
    (hd : g.distance a b w ρ = some d) (h : e ∈ g.kept a b w ρ d s t)
    {x : ℚ≥0} (hx : g.distance a s w ρ = some x) :
    g.distance a t w ρ = some (x + g.fee e) := by
  obtain ⟨hw, x', y, hx', hy, he⟩ := (g.mem_kept_iff e).mp h
  obtain rfl : x = x' := Option.some.inj (hx.symm.trans hx')
  obtain ⟨p, hpw, hpr, hp⟩ := (g.distance_eq_some_iff.mp hx).1
  obtain ⟨q, hqw, hqr, hq⟩ := (g.distance_eq_some_iff.mp hy).1
  have hprefix := (g.distance_split (p.cons e) q hd (max_le hpw hw)
    (max_le hpr ((g.start_le_peak q).trans hqr)) hqw hqr
    (by rw [cost_cons, hp, hq]; exact he)).1
  rwa [cost_cons, hp] at hprefix

/-- All prefixes in the generator attain their forward distances. Every
new vertex comes with the resource bound and every arrow with its width test. -/
theorem generated_prefix {s : g.generator a b w ρ d}
    (hd : g.distance a b w ρ = some d) (ha : g.resource a ≤ ρ)
    (p : Path (g.vertex a b w ρ d ha) s) :
    g.widthMax ((g.inclusion a b w ρ d).mapPath p) ≤ w ∧
    g.peak ((g.inclusion a b w ρ d).mapPath p) ≤ ρ ∧
    g.distance a s.val w ρ = some (g.cost ((g.inclusion a b w ρ d).mapPath p)) := by
  induction p with
  | nil => exact ⟨Nat.zero_le _, ha, g.distance_self a w ha⟩
  | @cons s t p e ih =>
    obtain ⟨hw, hr, hx⟩ := ih
    have hk : e.val ∈ g.kept a b w ρ d s.val t.val := e.property
    exact ⟨max_le hw ((g.mem_kept_iff e.val).mp hk).1, max_le hr t.property,
      g.distance_cons_of_mem_kept e.val hd hk hx⟩

/-- Theorem E.5. Any prefix of an optimal word lifts to the generator.
The suffix is carried explicitly so its shortest distance stays available. -/
private theorem lift_prefix {s : S} (hd : g.distance a b w ρ = some d)
    (ha : g.resource a ≤ ρ) (p : Path a s) (q : Path s b)
    (hpw : g.widthMax p ≤ w) (hpr : g.peak p ≤ ρ)
    (hqw : g.widthMax q ≤ w) (hqr : g.peak q ≤ ρ)
    (he : g.cost p + g.cost q = d) :
    ∃ r : Path (g.vertex a b w ρ d ha)
        (g.vertex a b w ρ d ((g.end_le_peak p).trans hpr)),
      (g.inclusion a b w ρ d).mapPath r = p := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons s t p e ih =>
    obtain ⟨hw, hew⟩ := max_le_iff.mp (show max (g.widthMax p) (g.width e) ≤ w from hpw)
    obtain ⟨hr, het⟩ := max_le_iff.mp (show max (g.peak p) (g.resource t) ≤ ρ from hpr)
    have hs := (g.end_le_peak p).trans hr
    have hw' : g.widthMax (e.toPath.comp q) ≤ w := by
      rw [widthMax_comp]
      exact max_le (max_le (Nat.zero_le _) hew) hqw
    have hr' : g.peak (e.toPath.comp q) ≤ ρ := by
      rw [peak_comp]
      exact max_le (max_le hs het) hqr
    have he' : g.cost p + g.cost (e.toPath.comp q) = d := by
      rw [cost_comp]
      change g.cost p + (0 + g.fee e + g.cost q) = d
      rw [zero_add, ← add_assoc]
      exact he
    obtain ⟨r, hrp⟩ := ih (e.toPath.comp q) hw hr hw' hr' he'
    have hstart := (g.distance_split p (e.toPath.comp q) hd hw hr hw' hr' he').1
    have hend := (g.distance_split (p.cons e) q hd hpw hpr hqw hqr he).2
    have hk : e ∈ g.kept a b w ρ d s t :=
      (g.mem_kept_iff e).mpr ⟨hew, _, _, hstart, hend, he⟩
    refine ⟨r.cons ⟨e, hk⟩, ?_⟩
    rw [Prefunctor.mapPath_cons, hrp]
    rfl

/-- Theorem E.5. At the computed distance, the image of the generator's
path map consists exactly of optimal words, without any simplicity restriction. -/
theorem generated_iff (hd : g.distance a b w ρ = some d)
    (ha : g.resource a ≤ ρ) (hb : g.resource b ≤ ρ) (p : Path a b) :
    (∃ r : Path (g.vertex a b w ρ d ha) (g.vertex a b w ρ d hb),
      (g.inclusion a b w ρ d).mapPath r = p) ↔
    g.widthMax p ≤ w ∧ g.peak p ≤ ρ ∧ g.cost p = d := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨hw, hr, hx⟩ := g.generated_prefix hd ha r
    exact ⟨hw, hr, Option.some.inj (hx.symm.trans hd)⟩
  · rintro ⟨hw, hr, hc⟩
    exact g.lift_prefix hd ha p .nil hw hr (Nat.zero_le _) hb ((add_zero _).trans hc)

/-- The state and arrow enumerations give a finite directed multigraph
in Theorem E.5, even when there are infinitely many optimal words. -/
theorem generator_finite (a b : S) (w ρ : ℕ) (d : ℚ≥0) :
    Finite (g.generator a b w ρ d) ∧
    ∀ s t : g.generator a b w ρ d, Finite (s ⟶ t) := by
  exact ⟨(finite_iff_enumerable _).mpr ⟨g.generatorStates a b w ρ d⟩,
    fun s t => (finite_iff_enumerable _).mpr ⟨g.generatorArrows a b w ρ d s t⟩⟩

/-- Theorem E.5. Starting only from a finite labelled quiver, the endpoints,
the width cap and reachability, compute both minima, a common attaining
simple path, and a finite generator for precisely all optimal words.
The bound on the one selected path imposes no bound on the generated words. -/
theorem finite_graph_optimization (h : ∃ q : Path a b, g.widthMax q ≤ w) :
    ∃ (ρ : ℕ) (d : ℚ≥0) (p : Path a b) (ha : g.resource a ≤ ρ) (hb : g.resource b ≤ ρ),
      g.result a b w = some (ρ, d, p) ∧
      p.vertices.Nodup ∧ p.length ≤ Fintype.card S - 1 ∧
      g.widthMax p ≤ w ∧ g.peak p = ρ ∧ g.cost p = d ∧
      (∀ q : Path a b, g.widthMax q ≤ w → ρ ≤ g.peak q) ∧
      (∀ q : Path a b, g.widthMax q ≤ w → g.peak q ≤ ρ → d ≤ g.cost q) ∧
      g.distance a b w ρ = some d ∧
      g.edgeTable a b w = some ⟨ρ, fun s t => g.kept a b w ρ d s.val t.val⟩ ∧
      g.optimalGraph a b w = some ⟨ρ, g.generator a b w ρ d⟩ ∧
      (Finite (g.generator a b w ρ d) ∧ ∀ s t : g.generator a b w ρ d, Finite (s ⟶ t)) ∧
      ∀ q : Path a b,
        (∃ r : Path (g.vertex a b w ρ d ha) (g.vertex a b w ρ d hb),
          (g.inclusion a b w ρ d).mapPath r = q) ↔
        g.widthMax q ≤ w ∧ g.peak q = ρ ∧ g.cost q = d := by
  cases hs : g.solve a b w with
  | none => exact (g.solve_eq_none_iff.mp hs h).elim
  | some p =>
    obtain ⟨hn, hw, hmin, hd⟩ := g.solve_spec hs
    have hr : g.result a b w = some (g.peak p, g.cost p, p) :=
      Option.map_eq_some_iff.mpr ⟨p, hs, rfl⟩
    have ht : g.edgeTable a b w =
        some ⟨g.peak p, fun s t => g.kept a b w (g.peak p) (g.cost p) s.val t.val⟩ :=
      Option.map_eq_some_iff.mpr ⟨_, hr, rfl⟩
    have hl := simple_length_le p hn
    rw [FinEnum.card_eq_fintypeCard] at hl
    refine ⟨g.peak p, g.cost p, p, g.start_le_peak p, g.end_le_peak p, hr, hn, hl,
      hw, rfl, rfl, hmin, (g.distance_eq_some_iff.mp hd).2, hd,
      ht, Option.map_eq_some_iff.mpr ⟨_, ht, rfl⟩, g.generator_finite _ _ _ _ _, ?_⟩
    intro q
    rw [g.generated_iff hd]
    exact ⟨fun ⟨hqw, hqr, hqc⟩ => ⟨hqw, le_antisymm hqr (hmin q hqw), hqc⟩,
      fun ⟨hqw, hqr, hqc⟩ => ⟨hqw, hqr.le, hqc⟩⟩

end Search

end Labels

end SHIGURE.FiniteGraphOptimization
