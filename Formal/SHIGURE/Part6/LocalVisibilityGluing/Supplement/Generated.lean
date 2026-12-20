import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Solve
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Supplement.Shared

/-! # Completion directly from individual reading instructions

Setting 20.24 and the algorithm of Theorem 20.25.

## Implementation notes

An endpoint copy is indexed by a proof of equality of patch indices.
Deciding this equality suffices to decide whether the copy is present.
The equality tests for a whole product can therefore be computed from
those on individual readings without any test on internal candidates.
-/

namespace SHIGURE.LocalVisibility.Supplement.Menu

open scoped NNRat
universe i d x w j z a
variable {I : Type i} {E : Type d} {X : I → Type x} {W : E → Type w} {J : Type j}
variable {S : Shared X W} [DecidableEq I] [DecidableEq E] [Fintype E]
variable {A : J → Type a} (initial : Publication S) (c : ∀ j, Reading X W (A j))

/-- Decide equality of two copies present exactly when the patch
is an endpoint. The type of values may itself be empty. -/
def eqCopy (p : Prop) [Decidable p] (V : Type a) [DecidableEq V] :
    DecidableEq (p → V) := fun x y =>
  if h : p then
    decidable_of_iff (x h = y h) ⟨fun e => funext fun _ => e, fun e => congrFun e h⟩
  else isTrue (funext fun a => (h a).elim)

variable [∀ j, DecidableEq (A j)]

/-- Compare the direct part and the two families of shared copies. -/
def eqGeneratedLocal (j : J) (i : I) :
    DecidableEq (((ofReadings initial c).extra j).localValue i) :=
  letI : ∀ d, DecidableEq (S.left d = i → Option (A j)) :=
    fun _ => eqCopy _ _
  letI : ∀ d, DecidableEq (S.right d = i → Option (A j)) :=
    fun _ => eqCopy _ _
  inferInstanceAs (DecidableEq
    (Option (A j) × (∀ d, S.left d = i → Option (A j)) × (∀ d, S.right d = i → Option (A j))))

/-- A shared reading uses just the supplied equality and the inactive tag. -/
def eqGeneratedShared (j : J) (d : E) :
    DecidableEq (((ofReadings initial c).extra j).sharedValue d) :=
  inferInstanceAs (DecidableEq (Option (A j)))

variable {Z : I → Type z} (e : ∀ i, X i → Z i) (ok : ∀ i, Set (Z i))
variable (T : Table X) [∀ i, DecidableEq (Z i)] [∀ i, DecidableEq (initial.localValue i)]
variable [∀ d, DecidableEq (W d)] [∀ d, DecidableEq (initial.sharedValue d)]
variable [∀ i, DecidablePred (· ∈ ok i)] [DecidableEq J]
variable (js : List J) (cover : ∀ j, j ∈ js) (price : J → ℚ≥0)

/-- Construct the complete answer from primitive patch and overlap
instructions, with only the original equality decisions as input. -/
def solveReadings :
    Completions ((ofReadings initial c).Sufficient e ok) price ⊕
      (ofReadings initial c).Obstruction e ok :=
  letI : ∀ i, DecidableEq ((ofReadings initial c).initial.localValue i) :=
    fun i => inferInstanceAs (DecidableEq (initial.localValue i))
  letI : ∀ d, DecidableEq ((ofReadings initial c).initial.sharedValue d) :=
    fun d => inferInstanceAs (DecidableEq (initial.sharedValue d))
  letI := eqGeneratedLocal initial c
  letI := eqGeneratedShared initial c
  (ofReadings initial c).solveTable e ok T js cover price

/-- The constructed decision detects exactly the solvable instances. -/
theorem solveReadings_success_iff :
    (∃ a, solveReadings initial c e ok T js cover price = .inl a) ↔
      ∃ s, (ofReadings initial c).Sufficient e ok s := by
  letI : ∀ i, DecidableEq ((ofReadings initial c).initial.localValue i) :=
    fun i => inferInstanceAs (DecidableEq (initial.localValue i))
  letI : ∀ d, DecidableEq ((ofReadings initial c).initial.sharedValue d) :=
    fun d => inferInstanceAs (DecidableEq (initial.sharedValue d))
  letI := eqGeneratedLocal initial c
  letI := eqGeneratedShared initial c
  exact (ofReadings initial c).solveTable_success_iff e ok T js cover price

end SHIGURE.LocalVisibility.Supplement.Menu
