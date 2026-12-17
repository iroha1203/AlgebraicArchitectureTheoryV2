import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverVertex

/-! # Inserting the least vertex of the support of a cell -/

noncomputable section
namespace SHIGURE.Cech.Cone
open CategoryTheory Opposite
universe u v w t r
variable {I : Type u} [LinearOrder I] {n : ℕ} {i : I}

/-- Insert a strictly smaller vertex without resorting any tail entries. -/
def prepend (s : Simplex I n) (h : i < s 0) : Simplex I (n+1) :=
  OrderEmbedding.ofStrictMono (Fin.cases (motive := fun _ => I) i (fun j => s j)) (by
    intro x y e
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => exact False.elim ((lt_irrefl _) e)
      | succ y =>
        exact h.trans_le (s.monotone (Fin.zero_le _))
    | succ x =>
      cases y using Fin.cases with
      | zero => exact False.elim (not_lt_of_ge (Fin.zero_le _) e)
      | succ y =>
        exact s.strictMono (Fin.succ_lt_succ_iff.mp e))

/-- The cone vertex occupies the first position. -/
theorem head (s : Simplex I n) (h : i < s 0) : prepend s h 0 = i := rfl

/-- The rest of the simplex is unchanged. -/
theorem tail (s : Simplex I n) (h : i < s 0) (j : Fin (n+1)) :
    prepend s h j.succ = s j := rfl

/-- Dropping the cone vertex recovers the original simplex. -/
theorem drop (s : Simplex I n) (h : i < s 0) : face (prepend s h) 0 = s := by
  ext j
  exact tail s h j

end SHIGURE.Cech.Cone
