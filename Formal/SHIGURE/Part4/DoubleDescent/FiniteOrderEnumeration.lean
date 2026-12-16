import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderSequence
import Mathlib.Data.Finite.Defs
import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Enumerating the directions of Theorem 10.6

## Implementation notes

The order in §10.3 is arbitrary. Choosing a fixed enumeration of a finite type
would realize only one order. Instead, remove position zero from the supplied
bijection at each step and transport its complement to the remaining directions.
Reading the choices back in the original index type lets us compare their order
directly with the input enumeration.
-/

namespace SHIGURE.Transition.FiniteOrder
open Residual
universe w u v a b k

namespace Sequence

/-- The tail used by `ofEquiv` enumerates exactly the directions left after the first step. -/
private def tailEquiv {n : ℕ} {I : Type w} (e : Fin (n + 1) ≃ I) : Fin n ≃ Rest (e 0) :=
  (finSuccAboveEquiv (0 : Fin (n + 1))).trans
    (e.subtypeEquiv (p := fun j => j ≠ 0) (q := fun i => i ≠ e 0)
      fun _ => (not_congr e.injective.eq_iff).symm)

/-- Turn a prescribed order of descent in §10.3 into successive choices of directions. -/
def ofEquiv : {n : ℕ} → {I : Type w} → (Fin n ≃ I) → Sequence I
  | 0, _, e => .done ⟨fun i => Fin.elim0 (e.symm i)⟩
  | _ + 1, _, e => .next (e 0) (ofEquiv (tailEquiv e))

/-- Read a descent order in the original coordinates by forgetting each complement proof. -/
def toList : {I : Type w} → Sequence I → List I
  | _, .done _ => []
  | _, .next i tail => i :: (toList tail).map Subtype.val

/-- The order actually processed by `ofEquiv` agrees position by position with the
enumeration supplied to the finite induction of Theorem 10.6. -/
theorem toList_ofEquiv {n : ℕ} {I : Type w} (e : Fin n ≃ I) :
    (ofEquiv e).toList = List.ofFn e := by
  induction n generalizing I with
  | zero => rw [ofEquiv, toList, List.ofFn_zero]
  | succ n ih =>
    rw [List.ofFn_succ, ofEquiv, toList, ih]
    exact congrArg (List.cons (e 0)) (List.map_ofFn (tailEquiv e) Subtype.val)

/-- The finiteness hypothesis of §10.3 suffices to start descent, including for zero directions. -/
theorem nonempty (I : Type w) [Finite I] : Nonempty (Sequence I) := by
  obtain ⟨_, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  exact ⟨ofEquiv e.symm⟩

end Sequence
end SHIGURE.Transition.FiniteOrder
