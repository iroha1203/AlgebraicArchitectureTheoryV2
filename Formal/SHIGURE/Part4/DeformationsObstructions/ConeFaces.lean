import Formal.SHIGURE.Part4.DeformationsObstructions.ConeInsert

/-! # Faces disjoint from the new vertex and the repeated vertex case -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}

/-- A strictly smaller vertex remains strictly smaller after deleting an entry. -/
theorem before_face (s : Simplex I (n+1)) (h : i < s 0) (k : Fin (n+2)) :
    i < face s k 0 :=
  h.trans_le (s.monotone (Fin.zero_le _))

/-- Deleting a tail vertex before or after insertion gives the same simplex. -/
theorem exchange (s : Simplex I (n+1)) (h : i < s 0) (k : Fin (n+2)) :
    face (prepend s h) k.succ = prepend (face s k) (before_face s h k) := by
  ext j
  cases j using Fin.cases with
  | zero =>
    change prepend s h (k.succ.succAbove 0) = _
    rw [Fin.succ_succAbove_zero,head,head]
  | succ j =>
    change prepend s h (k.succ.succAbove j.succ) = _
    rw [Fin.succ_succAbove_succ,tail,tail]
    rfl

/-- If the chosen vertex is already first, dropping it creates room. -/
theorem room (s : Simplex I (n+1)) : s 0 < face s 0 0 :=
  s.strictMono (show (0 : Fin (n+2)) < Fin.succ 0 from Nat.zero_lt_succ _)

/-- Reinserting that vertex after deletion reproduces the input. -/
theorem restore (s : Simplex I (n+1)) : prepend (face s 0) (room s) = s := by
  ext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- Every other face retains the original first vertex. -/
theorem retained (s : Simplex I (n+1)) (k : Fin (n+1)) :
    face s k.succ 0 = s 0 :=
  congrArg s (Fin.succ_succAbove_zero k)

end SHIGURE.Cech.Cone
