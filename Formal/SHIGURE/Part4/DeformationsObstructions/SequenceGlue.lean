import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceGlobal
import Formal.SHIGURE.Part4.DeformationsObstructions.SequenceIntegral

/-! # Gluing the entries of a matching pair of protocol solutions -/

noncomputable section
namespace SHIGURE.Alternating


open Cech

/-- There are just two places to check the recovered sequence. -/
theorem faces (s : Simplex (Fin 2) 0) :
    s = face edge 1 ∨ s = face edge 0 := by
  have e := Cech.point.right_inv s
  change Cech.point (s 0) = s at e
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (s 0) with h|h
  · left
    rw [h] at e
    exact e.symm.trans (by ext i; rw [show i = 0 by omega]; rfl)
  · right
    rw [h] at e
    exact e.symm.trans (by ext i; rw [show i = 0 by omega]; rfl)

/-- Matching in the localization on D(6) is literal equality in the common field. -/
theorem common (p : lifts.Choices) (hp : lifts.Matches p) (n : ℕ) :
    ((p (face edge 0)).val n).val = ((p (face edge 1)).val n).val :=
  congrArg (fun x : lifts.fiber (overlap U edge) => (x.val n).val) (hp edge)

/-- Each common entry is integral by the coprimality of the two denominators. -/
theorem glue_entry (p : lifts.Choices) (hp : lifts.Matches p) (n : ℕ) :
    ∃ z : ℤ, ∀ s, (z : ℚ) = ((p s).val n).val := by
  let a := cut (code_first (face edge 1) rfl).dvd ((p (face edge 1)).val n)
  let b := cut (code_second (face edge 0) (by decide)).dvd ((p (face edge 0)).val n)
  have e : b.val = a.val := common p hp n
  obtain ⟨z,hz⟩ := integral a.val a.property (e ▸ b.property)
  refine ⟨z,fun s => ?_⟩
  rcases faces s with rfl|rfl
  · exact hz
  · exact hz.trans e.symm

end SHIGURE.Alternating
