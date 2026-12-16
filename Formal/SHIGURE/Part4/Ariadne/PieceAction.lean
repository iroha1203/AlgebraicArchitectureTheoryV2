import Formal.SHIGURE.Part4.Ariadne.PieceComplex
import Formal.SHIGURE.Part4.Ariadne.AdjustmentDefect

/-! # Adjusted operations on closed parts in Construction 11.2

## Implementation notes

Use the original path evaluator with an arbitrary extension of the
edge correction. Independence on retained paths follows from the
transported sum. Zero extension gives one representative.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

namespace Closed
open Piece
variable {K : Cells V} (U : Closed K) (R : Selection p q X)

/-- A representative extending the adjusted edges to all names. -/
def adjusted (h : U.C1 R) : Operations X :=
  R.adjusted (extend (fun e : Edge V => R.A e.2.1) U.edges h)

/-- On the piece the operation uses exactly the given coordinate. -/
theorem adjusted_apply (h : U.C1 R) (e : U.edges) :
    U.adjusted R h e.val = R.base e.val ≫ R.act (h e) := by
  rw [adjusted, Selection.adjusted, extend_mem _ _ e.property]

/-- Adjustment commutes with restriction at every retained edge. -/
theorem adjusted_cut (h : R.C1) (e : U.edges) :
    U.adjusted R (U.cut1 R h) e.val = R.adjusted h e.val :=
  U.adjusted_apply R _ e

/-- The path of adjusted operations is independent of the extension. -/
theorem adjusted_path (h : R.C1) (a : Path x y) (ha : Along U.edges a) :
    Operations.path (U.adjusted R (U.cut1 R h)) a = Operations.path (R.adjusted h) a := by
  rw [adjusted, R.adjusted_path, R.adjusted_path, U.T_local R (cut_extend _ _) a ha]

variable {R} (H : Frame K R)
open Operations

/-- A retained comparison on the adjusted paths determines precisely
the sum of the local defect and the local differential. -/
theorem adjusted_defect_iff (h : U.C1 R) (f : U.faces) (c : R.A (K.tgt f.val)) :
    path (U.adjusted R h) (K.left f.val) ≫ arrow (H.compare f.val) =
    path (U.adjusted R h) (K.right f.val) ≫ R.act c ↔
    c = (U.delta H + U.d1 R h) f := by
  obtain ⟨a, rfl⟩ := cut_surjective (fun e : Edge V => R.A e.2.1) U.edges h
  obtain ⟨_, _, l, r⟩ := U.face f.val f.property
  rw [U.adjusted_path R _ _ l, U.adjusted_path R _ _ r, U.d1_cut]
  exact H.adjusted_defect_iff a f.val c

/-- The actual face equations on the piece reduce to the signed local equation. -/
theorem adjusted_iff (h : U.C1 R) :
    (∀ f : U.faces, path (U.adjusted R h) (K.left f.val) ≫ arrow (H.compare f.val) =
      path (U.adjusted R h) (K.right f.val)) ↔ U.d1 R h = -U.delta H := by
  have e : (∀ f : U.faces, path (U.adjusted R h) (K.left f.val) ≫ arrow (H.compare f.val) =
      path (U.adjusted R h) (K.right f.val)) ↔ (0 : U.C2 R) = U.delta H + U.d1 R h := by
    rw [funext_iff]
    exact forall_congr' fun f => by
      simpa only [R.act_zero, Category.comp_id] using U.adjusted_defect_iff H h f 0
  rw [e, eq_comm, add_eq_zero_iff_neg_eq, eq_comm]

end Closed
end SHIGURE.Ariadne
