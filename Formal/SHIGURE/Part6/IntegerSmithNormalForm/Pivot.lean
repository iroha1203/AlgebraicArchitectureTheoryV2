import Formal.SHIGURE.Part6.IntegerSmithNormalForm.Transform

/-! # A single improvement of the pivot (Lemmas 21.24 and 19.6)

## Implementation notes

The two reductions differ only at a non-divisible entry. For integers,
division with remainder gives a smaller positive pivot. For a general PID,
the new pivot generates a strictly larger ideal. We keep these measures
separate and reduce a bad entry of the first row by transposition.
The local arithmetic will be instantiated before applying the algorithm.
-/

namespace SHIGURE.Smith

open Matrix
universe u
variable {R : Type u} [CommRing R] {m n : ℕ}

/-- A computed matrix together with the changes already made and a local invariant. -/
structure Result (A : Mat R m n) (post : Mat R m n → Prop) where
  /-- The current rectangular matrix. -/
  mat : Mat R m n
  /-- Multipliers starting from the given input. -/
  change : Transform A mat
  /-- The property established at this stage. -/
  spec : post mat

/-- Prepend earlier changes of coordinates to a result. -/
def Result.prepend {A B : Mat R m n} {post : Mat R m n → Prop}
    (f : Transform A B) (r : Result B post) : Result A post :=
  ⟨r.mat, f.trans r.change, r.spec⟩

/-- An exact quotient and a choice of associates for initial nonzero pivots. -/
structure Arithmetic (R : Type u) [CommRing R] where
  /-- The quotient of the first argument by the second, used only for exact division. -/
  quot : R → R → R
  /-- Correctness of the available quotient. -/
  exact_mul : ∀ a b, a ∣ b → quot b a * a = b
  /-- The required normalization, positivity in Lemma 21.24. -/
  normal : R → Prop
  /-- The multiplier selecting the normalized associate. -/
  factor : R → Rˣ
  /-- Every nonzero entry can serve as a normalized pivot. -/
  normalize : ∀ a, a ≠ 0 → normal ((factor a).val * a)
  /-- Normalized pivots are nonzero. -/
  nonzero : ∀ a, normal a → a ≠ 0

/-- An exact quotient implements divisibility testing without an extra oracle. -/
def Arithmetic.divides (D : Arithmetic R) [DecidableEq R] (a b : R) : Decidable (a ∣ b) :=
  decidable_of_iff (D.quot b a * a = b)
    ⟨fun h => ⟨_, h.symm.trans (mul_comm _ _)⟩, D.exact_mul a b⟩

/-- A method for improving one pivot using a bad entry of its column.
Neither clearing an axis nor diagonalization is supplied by this interface. -/
structure Strategy (R : Type u) [CommRing R] extends Arithmetic R where
  /-- Strict decrease of the pivot. -/
  smaller : R → R → Prop
  /-- Termination measure for successive improvements. -/
  wf : WellFounded smaller
  /-- One two-row operation in the Euclidean or Bézout algorithm. -/
  improve : ∀ {m n} (A : Mat R (m+1) (n+1)) (i : Fin (m+1)),
    normal (A 0 0) → ¬ A 0 0 ∣ A i 0 →
    Result A (fun B => normal (B 0 0) ∧ smaller (B 0 0) (A 0 0))

/-- A non-divisible column entry is away from the pivot. -/
theorem off_pivot {A : Mat R (m+1) (n+1)} {i} (h : ¬ A 0 0 ∣ A i 0) : i ≠ 0 :=
  fun e => h (e.symm ▸ dvd_refl _)

/-- Use precisely the same improvement for a non-divisible first-row entry. -/
def Strategy.improveRow (D : Strategy R) (A : Mat R (m+1) (n+1)) (j : Fin (n+1))
    (ha : D.normal (A 0 0)) (h : ¬ A 0 0 ∣ A 0 j) :
    Result A (fun B => D.normal (B 0 0) ∧ D.smaller (B 0 0) (A 0 0)) :=
  let r := D.improve Aᵀ j ha h
  ⟨r.matᵀ, r.change.transpose, r.spec⟩

end SHIGURE.Smith
