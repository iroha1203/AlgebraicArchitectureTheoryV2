import Mathlib.Data.List.Pairwise
import Formal.SHIGURE.Part6.OccurrenceIdentity.ProductReadings

/-! # Numbering classes in finite fibers (Theorem 17.11)

## Implementation notes

The finite search of Proposition 17.8 supplies an enumeration and a decidable
candidate relation. Theorem 17.11 also supplies equality tests for readings.
Filtering by the initial reading before applying `List.pwFilter` lets different
fibers reuse the same numbers. Keeping actual occurrences as representatives
avoids choosing a section of the quotient. The search uses `List.findIdx` so
only the candidate relation is tested when matching representatives.
-/

namespace SHIGURE.Occurrence

universe u

variable {X W : Type u} [DecidableEq W] (xs : List X) (p : X → W)
  (θ : Setoid X) [DecidableRel θ.r]

/-- Theorem 17.11, keep the last occurrence of each class in the fiber over `w`. -/
def fiberReps (w : W) : List X :=
  (xs.filter fun x => decide (p x = w)).pwFilter fun x y => ¬ θ.r x y

/-- Theorem 17.11, the zero-based attribute value local to the fiber of `x`. -/
def fiberIndex (x : X) : ℕ :=
  (fiberReps xs p θ (p x)).findIdx fun y => decide (θ.r x y)

/-- The representatives lie in the prescribed fiber, even for a partial enumeration. -/
theorem reading_of_mem_fiberReps {w : W} {x : X} (hx : x ∈ fiberReps xs p θ w) :
    p x = w := by
  have hm := List.pwFilter_subset (R := fun x y => ¬ θ.r x y) _ hx
  exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- Each position in `fiberReps` gives an occurrence in the fiber used in Theorem 17.11. -/
theorem fiberReps_get_reading (w : W) (i : Fin (fiberReps xs p θ w).length) :
    p ((fiberReps xs p θ w).get i) = w :=
  reading_of_mem_fiberReps xs p θ (List.get_mem _ i)

/-- Positions in `fiberReps` inject into the fiber quotient, giving the counting lower bound. -/
theorem fiberReps_get_injective (w : W) {i j : Fin (fiberReps xs p θ w).length}
    (h : θ.r ((fiberReps xs p θ w).get i) ((fiberReps xs p θ w).get j)) : i = j := by
  have hp : (fiberReps xs p θ w).Pairwise (fun x y => ¬ θ.r x y) :=
    List.pairwise_pwFilter _
  rcases Nat.lt_trichotomy i.val j.val with hij | hij | hji
  · exact (List.pairwise_iff_get.mp hp i j hij h).elim
  · exact Fin.ext hij
  · exact (List.pairwise_iff_get.mp hp j i hji (θ.iseqv.symm h)).elim

/-- Transitivity ensures that `fiberReps` retains a representative of every listed class. -/
theorem exists_mem_fiberReps {x : X} (hx : x ∈ xs) :
    ∃ y ∈ fiberReps xs p θ (p x), θ.r x y := by
  have htrans : ∀ {a b c}, ¬ θ.r a c → ¬ θ.r a b ∨ ¬ θ.r b c :=
    fun {_ _ _} hac => not_and_or.mp fun hab => hac (θ.iseqv.trans hab.1 hab.2)
  by_contra h
  have hn : ∀ y ∈ fiberReps xs p θ (p x), ¬ θ.r x y := fun y hy hr => h ⟨y, hy, hr⟩
  exact (List.forall_mem_pwFilter (R := fun a b => ¬ θ.r a b) htrans x _).mp hn x
    (List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩) (θ.iseqv.refl x)

/-- With Proposition 17.8's exhaustive enumeration, the search for `fiberIndex` succeeds. -/
theorem fiberIndex_lt (all : ∀ x, x ∈ xs) (x : X) :
    fiberIndex xs p θ x < (fiberReps xs p θ (p x)).length := by
  obtain ⟨y, hy, hr⟩ := exists_mem_fiberReps xs p θ (all x)
  exact List.findIdx_lt_length_of_exists ⟨y, hy, decide_eq_true hr⟩

/-- A position in the same fiber is the label of `x` exactly when it represents its class. -/
theorem fiberIndex_eq_get_iff {x : X} {w : W} (h : p x = w)
    (i : Fin (fiberReps xs p θ w).length) :
    fiberIndex xs p θ x = i.val ↔ θ.r x ((fiberReps xs p θ w).get i) := by
  unfold fiberIndex
  rw [h, List.findIdx_eq i.isLt]
  refine ⟨fun e => of_decide_eq_true e.1, fun hr => ⟨decide_eq_true hr, ?_⟩⟩
  intro j hj
  apply decide_eq_false
  intro hxy
  let k : Fin (fiberReps xs p θ w).length := ⟨j, hj.trans i.isLt⟩
  have he := fiberReps_get_injective xs p θ w (i := k) (j := i)
    (θ.iseqv.trans (θ.iseqv.symm hxy) hr)
  exact hj.ne (congrArg Fin.val he)

/-- Theorem 17.11, the attribute computed from an exhaustive list distinguishes precisely
the classes of `θ` among occurrences with the same initial reading. -/
theorem fiberIndex_eq_iff (all : ∀ x, x ∈ xs) {x y : X} (h : p x = p y) :
    fiberIndex xs p θ x = fiberIndex xs p θ y ↔ θ.r x y := by
  let i := (⟨fiberIndex xs p θ y, fiberIndex_lt xs p θ all y⟩ :
    Fin (fiberReps xs p θ (p y)).length)
  have hy := (fiberIndex_eq_get_iff xs p θ (x := y) rfl i).mp rfl
  exact (fiberIndex_eq_get_iff xs p θ h i).trans
    ⟨fun hx => θ.iseqv.trans hx (θ.iseqv.symm hy), fun hxy => θ.iseqv.trans hxy hy⟩

end SHIGURE.Occurrence
