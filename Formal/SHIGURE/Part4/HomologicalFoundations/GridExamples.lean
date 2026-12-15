import Formal.SHIGURE.Part4.HomologicalFoundations.GridSingle
import Formal.SHIGURE.Part4.HomologicalFoundations.GridResolution
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleExamples

/-! # Nonzero kernel and image on the total diagonals in C.1 -/

namespace SHIGURE.Transitivity
open CategoryTheory Simplicial Opposite
universe u

namespace Grid
variable {R : Type u} [CommRing R] {K L : Grid R}

/-- Nonzero kernel and image on one coordinate remain nonzero in the
total degree containing that coordinate. -/
theorem total_separates (g : K ⟶ L) {i j n : ℕ} (e : i + j = n)
    (h : (∃ x, x ≠ 0 ∧ component g i j x = 0) ∧ (∃ y, component g i j y ≠ 0)) :
    (∃ x, x ≠ 0 ∧ (totalMap g).f n x = 0) ∧ (∃ y, (totalMap g).f n y ≠ 0) := by
  obtain ⟨⟨x, hx, h0⟩, ⟨y, hy⟩⟩ := h
  refine ⟨⟨K.single e x, fun he => hx ?_, ?_⟩, ⟨K.single e y, fun he => hy ?_⟩⟩
  · exact (single_same K e x).symm.trans (congrArg (fun z : K.diagonal n => z.val i j) he)
  · change onDiagonal g n (K.single e x) = 0
    rw [onDiagonal_single, h0]
    apply Subtype.ext
    simp [single]
  · change onDiagonal g n (K.single e y) = 0 at he
    rw [onDiagonal_single] at he
    exact (single_same L e _).symm.trans (congrArg (fun z : L.diagonal n => z.val i j) he)

end Grid

/-- In every degree both behaviours already occur at vertical degree
zero of the actual double resolution, for any nonzero target. -/
theorem total_projection_separates {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k}
    (f : B →ₐ[k] A) [Nontrivial A] (n : ℕ) :
    (∃ x, x ≠ 0 ∧ (totalSequence f).g.f n x = 0) ∧
      (∃ y, (totalSequence f).g.f n y ≠ 0) :=
  Grid.total_separates ((Grid.alternating A).map (secondMap f)) (Nat.add_zero n)
    (projection_separates f (op ⦋n⦌, op ⦋0⦌))

end SHIGURE.Transitivity
