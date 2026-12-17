import Formal.SHIGURE.Part4.DeformationsObstructions.TurnWordData

/-! # Restriction of repair words in the cyclic family of Section 12.4 -/

noncomputable section
namespace SHIGURE.Rotation
universe u v w i
variable {V : Type u} {E : Type v} {I : Type i}
variable {m : ℕ}
namespace Graph

open Cech CategoryTheory Opposite
variable {A B : Set (V ⊕ E)}
open FreeAbelianGroup

/-- Naturality of `perform` in Section 12.4. For any inclusion of regions,
forgetting components preserves composition and inverses of permutations. -/
theorem perform_cut (h : A ⊆ B) (w : FreeAbelianGroup (atoms m B)) :
    (perform m A (FreeAbelianGroup.map (cutAtom h) w)).toMul =
      cutAtom h (perform m B w).toMul := by
  induction w using FreeAbelianGroup.induction_on with
  | C0 => simp only [map_zero, toMul_zero, map_one]
  | C1 x => rw [map_of_apply, perform_of, perform_of]
  | Cn x ih => simp only [map_neg, toMul_neg, map_inv, ih]
  | Cp x y hx hy => simp only [map_add, toMul_add, map_mul, hx, hy]

/-- Vertex form of `perform_cut` for the state action in Section 12.4.
A vertex of the smaller region belongs to the larger one by inclusion. -/
theorem perform_cut_apply (h : A ⊆ B) (w : FreeAbelianGroup (atoms m B)) (v : Point A) :
    (perform m A (FreeAbelianGroup.map (cutAtom h) w)).toMul.val v =
      (perform m B w).toMul.val ⟨v.val, h v.property⟩ :=
  congrArg (fun s : atoms m A => s.val v) (perform_cut h w)

end Graph
end SHIGURE.Rotation
