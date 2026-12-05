import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolFiniteFragmentModels
import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolTransport
import Mathlib.Data.Fin.Tuple.Basic
import Lean.Elab.Tactic.Omega

/-! # Every terminal value and every finite-fragment semantic arrow

Backward substitution constructs all finite solutions over any commutative
ring. No division by two, nontriviality, or infinite-solution existence is
used. The resulting equivalence is composed with the actual finite-model
Hom classification, rather than replacing semantic arrows by their image.
-/

universe u

namespace SHIGURE.SemanticChanges.AffineProtocol.FiniteFragment

open CategoryTheory

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Starting from the terminal value, recursively solve the preceding original equations. -/
def backwardValue (a b : ℕ → R) (N : ℕ) (t : R) : ℕ → R
  | 0 => t
  | k + 1 => 2 * backwardValue a b N t k + (b (N - (k + 1)) - a (N - (k + 1)))

/-- Backward substitution at the original retained state indices. -/
def backwardSequence (a b : ℕ → R) (N : ℕ) (t : R) (i : Fin (N + 1)) : R :=
  backwardValue a b N t (N - i.val)

/-- The terminal state is exactly the freely supplied value. -/
theorem backwardSequence_terminal (a b : ℕ → R) (N : ℕ) (t : R) :
    backwardSequence a b N t (Fin.last N) = t := by
  simp only [backwardSequence, Fin.val_last, Nat.sub_self, backwardValue]

/-- Every internal equation is solved by the same backward substitution, over arbitrary rings. -/
theorem backwardSequence_solution (a b : ℕ → R) (N : ℕ) (t : R) :
    IsSolution N a b (backwardSequence a b N t) := by
  intro i
  have inside := i.isLt
  have distance : N - i.val = (N - (i.val + 1)) + 1 := by omega
  have stage : N - ((N - (i.val + 1)) + 1) = i.val := by omega
  change backwardValue a b N t (N - i.val) -
    2 * backwardValue a b N t (N - (i.val + 1)) = b i.val - a i.val
  rw [distance, backwardValue, stage]
  ring

/-- Every freely chosen terminal value gives a full finite solution. -/
def backwardSolution (a b : ℕ → R) (N : ℕ) (t : R) : Solutions N a b :=
  ⟨backwardSequence a b N t, backwardSequence_solution a b N t⟩

/-- The original finite equations uniquely determine every earlier value from the terminal one. -/
theorem backwardSolution_recovers {a b : ℕ → R} {N : ℕ} (c : Solutions N a b) :
    backwardSolution a b N (c.val (Fin.last N)) = c := by
  apply Subtype.ext
  funext i
  induction i using Fin.reverseInduction with
  | last => exact backwardSequence_terminal a b N (c.val (Fin.last N))
  | cast i ih =>
    have constructed := (backwardSolution a b N (c.val (Fin.last N))).property i
    have original := c.property i
    change (backwardSolution a b N (c.val (Fin.last N))).val i.succ = c.val i.succ at ih
    rw [ih] at constructed
    linear_combination constructed - original

/-- Example 7.11: all finite solutions correspond to an arbitrary terminal coefficient. -/
def terminalEquiv (a b : ℕ → R) (N : ℕ) : Solutions N a b ≃ R where
  toFun c := c.val (Fin.last N)
  invFun := backwardSolution a b N
  left_inv := backwardSolution_recovers
  right_inv := backwardSequence_terminal a b N

/-- Every native semantic arrow of the finite fragment is uniquely determined by an arbitrary terminal value. -/
def finiteFragmentHomEquiv (a b : ℕ → R) (N : ℕ) :
    (fixedModel R a N ⟶ fixedModel R b N) ≃ R :=
  protocolHomEquiv.trans (terminalEquiv a b N)

/-- The Hom classification reads the original arrow's terminal zero-input image. -/
theorem finiteFragmentHomEquiv_apply {a b : ℕ → R} {N : ℕ}
    (f : fixedModel R a N ⟶ fixedModel R b N) :
    finiteFragmentHomEquiv a b N f = stateValue f (Fin.last N) 0 := rfl

/-- The inverse is an actual finite fixed-model arrow for every terminal value. -/
theorem finiteFragmentHomEquiv_symm_state (a b : ℕ → R) (N : ℕ) (t : R)
    (i : Fin (N + 1)) (x : R) :
    stateValue ((finiteFragmentHomEquiv a b N).symm t) i x =
      x + backwardSequence a b N t i := rfl

/-- At N=0, the only retained coefficient is completely unconstrained. -/
theorem zero_fragment_value (a b : ℕ → R) (t : R) :
    stateValue ((finiteFragmentHomEquiv a b 0).symm t) 0 0 = t := by
  change (0 + backwardSequence a b 0 t 0 : R) = t
  simp only [backwardSequence, backwardValue, zero_add]

/-- Equal endpoints have the zero finite solution at every length, including zero. -/
theorem zero_solution (a : ℕ → R) (N : ℕ) : IsSolution N a a (fun _ => 0) := by
  intro i
  simp only [mul_zero, sub_self]

/-- The finite equations are a real condition once an internal connecting edge is retained. -/
theorem integer_zero_not_solution :
    ¬ IsSolution 1 (fun _ => (0 : ℤ)) (fun _ => 1) (fun _ => 0) := by
  intro h
  have bad := h (0 : Fin 1)
  norm_num at bad

/-- Arbitrary coefficient maps preserve every equation and every original finite coefficient. -/
def mapSolution (f : R →+* S) {a b : ℕ → R} {N : ℕ} (c : Solutions N a b) :
    Solutions N (f ∘ a) (f ∘ b) := ⟨f ∘ c.val, by
  intro i
  have h := congrArg f (c.property i)
  simpa only [map_sub, map_mul, map_ofNat, Function.comp_apply] using h⟩

/-- Choosing the terminal value commutes with every ring map, without flatness assumptions. -/
theorem terminalEquiv_natural (f : R →+* S) {a b : ℕ → R} {N : ℕ} (c : Solutions N a b) :
    terminalEquiv (f ∘ a) (f ∘ b) N (mapSolution f c) = f (terminalEquiv a b N c) := rfl

/-- Every finite backward-substitution value transports by the original ring map. -/
theorem backwardSequence_natural (f : R →+* S) (a b : ℕ → R) (N : ℕ) (t : R)
    (i : Fin (N + 1)) :
    backwardSequence (f ∘ a) (f ∘ b) N (f t) i = f (backwardSequence a b N t i) := by
  have all (k : ℕ) : backwardValue (f ∘ a) (f ∘ b) N (f t) k =
      f (backwardValue a b N t k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [backwardValue, ih, map_add, map_mul, map_ofNat, map_sub, Function.comp_apply]
  exact all (N - i.val)

end SHIGURE.SemanticChanges.AffineProtocol.FiniteFragment
