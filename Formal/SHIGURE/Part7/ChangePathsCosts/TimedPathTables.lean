import Formal.SHIGURE.Part7.ChangePathsCosts.TimedPathPullback
import Formal.SHIGURE.Part7.ChangePathsCosts.TreeEnumeration

/-! # Finite traversal and comparison tests for the timed path variables (Theorem E.6)

## Implementation notes

The traversal takes the primitive state, rule and component comparison enumerations
from Theorem 23.2. Later choices may depend on all the preceding endpoint tags.
A comparison is accepted by three finite lists of commuting equations. The equality
test at a pair of states must check their actual theory and state actions. Distinct
codes may have equal realizations. We prove exact coverage of the ambient Hom type
after the zero-cost min-plus computation, without quotienting by isomorphism classes.
-/

namespace SHIGURE.TimedPaths

open CategoryTheory SHIGURE.SemanticChanges SHIGURE.ConstrainedChanges
  SHIGURE.Observation SHIGURE.FiniteDetermination.Search SHIGURE.TreeOptimization

universe c ch w wh e eh j

variable {W : Type w} [Groupoid.{wh} W] {E : Type e} [Groupoid.{eh} E]
    {J : Type j}

/-- The exact finite clock, including the empty family of steps at length zero. -/
def times (n : ℕ) : Enumeration (Fin n) :=
  ⟨List.finRange n, List.mem_finRange⟩

namespace PathTable

variable (S T : E ⥤ W) (n : ℕ) (pos : J → Fin (n + 1)) (fixed : J → W)

/-- An iterated dependent sum and product order in which every type of the next
incidence table is determined by the preceding choices. -/
abbrev Tuples :=
  Σ v : Fin (n + 1) → W, Σ r : Fin n → E,
    (∀ i : Fin n, v i.castSucc ⟶ S.obj (r i)) ×
    (∀ i : Fin n, T.obj (r i) ⟶ v i.succ) ×
    (∀ k, v (pos k) ⟶ fixed k)

/-- Exact conversion between the traversal order and the mathematical table fields. -/
def tupleEquiv : Tuples S T n pos fixed ≃ PathTable S T n pos fixed where
  toFun z := ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩
  invFun x := ⟨x.vertex, x.step, x.src, x.tgt, x.pin⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Enumerate every path tuple from the separate primitive traversals, preserving
all rule witnesses and each external identification. -/
def enumerate [DecidableEq J] (pins : Enumeration J) (states : Enumeration W)
    (rules : Enumeration E) (arrows : ∀ u v : W, Enumeration (u ⟶ v)) :
    Enumeration (PathTable S T n pos fixed) :=
  recode (sigma ((times (n + 1)).pi fun _ => states) fun v =>
    sigma ((times n).pi fun _ => rules) fun r =>
    product ((times n).pi fun i => arrows (v i.castSucc) (S.obj (r i)))
      (product ((times n).pi fun i => arrows (T.obj (r i)) (v i.succ))
        (pins.pi fun k => arrows (v (pos k)) (fixed k)))) (tupleEquiv S T n pos fixed)

end PathTable

variable {S T : E ⥤ W} {n : ℕ} {pos : J → Fin (n + 1)} {fixed : J → W}
    {C : Type c} [Category.{ch} C]
    (x y : PathTable S T n pos fixed)

/-- Independent search over all state and witnessed rule comparisons. -/
def parts (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (steps : ∀ u v : E, Enumeration (u ⟶ v)) : Enumeration (Parts x y) :=
  product ((times (n + 1)).pi fun i => arrows (x.vertex i) (y.vertex i))
    ((times n).pi fun i => steps (x.step i) (y.step i))

variable (pins : Enumeration J) (same : ∀ {u v : W}, (u ⟶ v) → (u ⟶ v) → Bool)

/-- Check both incidences of every rule and every fixed identification. -/
def check (a : Parts x y) : Bool :=
  (times n).values.all (fun i =>
    same (a.1 i.castSucc ≫ y.src i) (x.src i ≫ S.map (a.2 i))) &&
  ((times n).values.all (fun i =>
    same (T.map (a.2 i) ≫ y.tgt i) (x.tgt i ≫ a.1 i.succ)) &&
   pins.values.all (fun k => same (a.1 (pos k) ≫ y.pin k) (x.pin k)))

/-- The terminating traversal checks precisely the original finite lists of equations. -/
theorem check_iff (a : Parts x y) :
    check x y pins same a = true ↔
      (∀ i : Fin n, same (a.1 i.castSucc ≫ y.src i) (x.src i ≫ S.map (a.2 i)) = true) ∧
      (∀ i : Fin n, same (T.map (a.2 i) ≫ y.tgt i) (x.tgt i ≫ a.1 i.succ) = true) ∧
      ∀ k, same (a.1 (pos k) ≫ y.pin k) (x.pin k) = true := by
  simp only [check, Bool.and_eq_true, all_iff]

/-- The zero-cost dynamic program operates on the full primitive comparison search. -/
def comparisons (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (steps : ∀ u v : E, Enumeration (u ⟶ v)) : List (Parts x y) :=
  (solveScan (parts x y arrows steps)
    (Scan.test .naturality (check x y pins same) (check_iff x y pins same)) (fun _ => 0)).2

/-- Every successful comparison is returned, even when other comparisons have identical cost. -/
theorem mem_comparisons_iff (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (steps : ∀ u v : E, Enumeration (u ⟶ v)) (a : Parts x y) :
    a ∈ comparisons x y pins same arrows steps ↔ check x y pins same a = true :=
  (mem_zeroScan_iff (parts x y arrows steps)
    (Scan.test .naturality (check x y pins same) (check_iff x y pins same)) a).trans
      (check_iff x y pins same a).symm

namespace Reading

variable (R : Reading S T C)
    (ok : ∀ {u v : W} (f g : u ⟶ v), same f g = true ↔ R.states.map f = R.states.map g)

/-- Equality in the core is tested on the forward arrow. -/
private theorem eq_iff {A B : ModelGroupoid C} (f g : A ⟶ B) :
    f = g ↔ f.iso.hom = g.iso.hom :=
  ⟨fun h => congrArg (fun a => a.iso.hom) h, Core.hom_ext⟩

include ok

/-- A primitive source test is equivalent to the source square of the actual changes. -/
theorem src_iff (a : Parts x y) (i : Fin n) :
    same (a.1 i.castSucc ≫ y.src i) (x.src i ≫ S.map (a.2 i)) = true ↔
      (R.states.map (a.1 i.castSucc)).iso.hom ≫ ((R.path y).fst.sourceIso i).hom =
        ((R.path x).fst.sourceIso i).hom ≫ (R.steps.map (a.2 i)).iso.hom.left := by
  have h : R.states.map (S.map (a.2 i)) ≫ R.src.hom.app (y.step i) =
      R.src.hom.app (x.step i) ≫ (R.steps ⋙ source C).map (a.2 i) :=
    R.src.hom.naturality (a.2 i)
  rw [ok, R.states.map_comp, R.states.map_comp, ← cancel_mono (R.src.hom.app (y.step i)),
    Category.assoc, Category.assoc (R.states.map (x.src i)), h,
    ← Category.assoc (R.states.map (x.src i))]
  exact eq_iff _ _

/-- A primitive target test is equivalent to the target square of the actual changes. -/
theorem tgt_iff (a : Parts x y) (i : Fin n) :
    same (T.map (a.2 i) ≫ y.tgt i) (x.tgt i ≫ a.1 i.succ) = true ↔
      (R.steps.map (a.2 i)).iso.hom.right ≫ ((R.path y).fst.targetIso i).hom =
        ((R.path x).fst.targetIso i).hom ≫ (R.states.map (a.1 i.succ)).iso.hom := by
  have h : (R.steps ⋙ target C).map (a.2 i) ≫ R.tgt.inv.app (y.step i) =
      R.tgt.inv.app (x.step i) ≫ R.states.map (T.map (a.2 i)) :=
    R.tgt.inv.naturality (a.2 i)
  rw [ok, R.states.map_comp, R.states.map_comp, ← cancel_epi (R.tgt.inv.app (x.step i)),
    ← Category.assoc, ← Category.assoc _ (R.states.map (x.tgt i)), ← h,
    Category.assoc ((R.steps ⋙ target C).map (a.2 i))]
  exact eq_iff _ _

/-- The primitive checks are both sound and complete for the pullback equation. -/
theorem check_iff_compatible (a : Parts x y) :
    check x y pins same a = true ↔
      Compatible (R.path x) (R.path y) (R.candidate x y a) := by
  rw [check_iff]
  refine and_congr (forall_congr' fun i => R.src_iff x y same ok a i)
    (and_congr (forall_congr' fun i => R.tgt_iff x y same ok a i) ?_)
  refine forall_congr' fun k => ?_
  rw [ok, R.states.map_comp]
  exact eq_iff _ _

/-- Certified assembly of an actual morphism from a returned comparison row. -/
def comparison (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (steps : ∀ u v : E, Enumeration (u ⟶ v))
    (a : Parts x y) (ha : a ∈ comparisons x y pins same arrows steps) :
    R.path x ⟶ R.path y :=
  assembleHom (R.candidate x y a)
    ((R.check_iff_compatible x y pins same ok a).mp
      ((mem_comparisons_iff x y pins same arrows steps a).mp ha))

/-- Theorem E.6, fullness on the actual named objects. Every morphism of the ambient
fixed path groupoid occurs, including all distinct automorphisms. -/
theorem comparisons_complete (h₀ : ∃ k, pos k = 0)
    (arrows : ∀ u v : W, Enumeration (u ⟶ v))
    (steps : ∀ u v : E, Enumeration (u ⟶ v))
    (f : R.path x ⟶ R.path y) :
    ∃ a, ∃ ha : a ∈ comparisons x y pins same arrows steps,
      R.comparison x y pins same ok arrows steps a ha = f := by
  obtain ⟨a, ha⟩ := R.cover_hom x y h₀ f
  have hm : a ∈ comparisons x y pins same arrows steps := by
    rw [mem_comparisons_iff, R.check_iff_compatible x y pins same ok, ha]
    exact readHom_compatible f
  refine ⟨a, hm, ?_⟩
  apply (homEquiv (R.path x) (R.path y)).symm.injective
  exact Subtype.ext ha

end Reading

end SHIGURE.TimedPaths
