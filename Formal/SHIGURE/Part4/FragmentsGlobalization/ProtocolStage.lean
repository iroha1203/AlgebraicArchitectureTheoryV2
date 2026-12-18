import Formal.SHIGURE.Part4.FragmentsGlobalization.ProtocolPoints
import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolFiniteFragmentSolutions

/-! # Restriction on consecutive finite protocols in Example 13.6 -/

noncomputable section
namespace SHIGURE.Protocol
universe u v w t r z
open CategoryTheory SemanticChanges.AffineProtocol
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]

/-- All arrows of the actual finite fragment, including the last state. -/
abbrev Stage (a : ℕ → R) (n : ℕ) :=
  FiniteFragment.fixedModel R (fun _ => 0) n ⟶ FiniteFragment.fixedModel R a n

/-- The last state is a free coordinate on the finite fragment. -/
def terminal (a : ℕ → R) (n : ℕ) : Stage a n ≃ R :=
  FiniteFragment.finiteFragmentHomEquiv (fun _ => 0) a n

/-- Forget only the last entry and the last equation. -/
def drop {a : ℕ → R} {n : ℕ} (f : Stage a (n+1)) : Stage a n :=
  FiniteFragment.fixedMap
    ⟨fun i => FiniteFragment.stateValue f i.castSucc 0,
      fun i => (FiniteFragment.extracted_solution f) i.castSucc⟩

/-- The induced arrow keeps all common states on all inputs. -/
theorem drop_state {a : ℕ → R} {n : ℕ} (f : Stage a (n+1)) (i : Fin (n+1)) (x : R) :
    FiniteFragment.stateValue (drop f) i x =
      FiniteFragment.stateValue f i.castSucc x :=
  (FiniteFragment.state_normalForm f i.castSucc x).symm

/-- Transition on terminal coordinates, with the indicated positive sign. -/
theorem transition {a : ℕ → R} {n : ℕ} (f : Stage a (n+1)) :
    terminal a n (drop f) = 2 * terminal a (n+1) f + a n := by
  change FiniteFragment.stateValue (drop f) (Fin.last n) 0 = _
  rw [drop_state,add_comm _ (a n)]
  apply sub_eq_iff_eq_add.mp
  exact (FiniteFragment.extracted_solution f (Fin.last n)).trans (sub_zero _)

/-- Restricting an infinite native arrow reads precisely its original coordinate. -/
theorem restrict_terminal {a : ℕ → R} (f : fixedModel R (fun _ => 0) ⟶ fixedModel R a)
    (n : ℕ) : terminal a n (FiniteFragment.restrictHom n f) = (arrows a f).val n :=
  FiniteFragment.restrictHom_state n f (Fin.last n) 0

end SHIGURE.Protocol
