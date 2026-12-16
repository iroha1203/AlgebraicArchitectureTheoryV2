import Formal.SHIGURE.Part4.Ariadne.PieceNested
import Formal.SHIGURE.Part4.Ariadne.AdjustmentScript

/-! # Complex identities and the actual defect on closed parts in Section 11.1

## Implementation notes

Each identity on the closed piece is obtained by an arbitrary extension
in its source degree. Only restriction is used as a cochain map.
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

variable {R} (H : Frame K R)

include H in
/-- The first complex relation on an arbitrary closed piece. -/
theorem d1_d0 (b : U.C0 R) : U.d1 R (U.d0 R b) = 0 := by
  obtain ⟨b, rfl⟩ := cut_surjective R.A U.vertices b
  rw [U.d0_cut, U.d1_cut, H.d1_d0, map_zero]

include H in
/-- The second complex relation on an arbitrary closed piece. -/
theorem d2_d1 (h : U.C1 R) : U.d2 R (U.d1 R h) = 0 := by
  obtain ⟨h, rfl⟩ := cut_surjective (fun e : Edge V => R.A e.2.1) U.edges h
  rw [U.d1_cut, U.d2_cut, H.d2_d1, map_zero]

/-- The original comparison on each retained face determines the local defect. -/
def delta : U.C2 R := U.cut2 R H.delta

/-- Evaluation recovers the original kernel element. -/
theorem delta_apply (f : U.faces) : U.delta H f = H.delta f.val := rfl

/-- The local defect satisfies the actual comparison equation (11.2). -/
theorem delta_spec (f : U.faces) :
    R.path (K.left f.val) ≫ arrow (H.compare f.val) =
      R.path (K.right f.val) ≫ R.act (U.delta H f) :=
  H.delta_spec f.val

/-- The equation on a retained face determines the local value uniquely. -/
theorem delta_unique (f : U.faces) (c : R.A (K.tgt f.val))
    (h : R.path (K.left f.val) ≫ arrow (H.compare f.val) =
      R.path (K.right f.val) ≫ R.act c) : c = U.delta H f :=
  H.delta_unique f.val c h

/-- Restricting through a larger piece preserves the same defect. -/
theorem delta_res {W : Closed K} (h : U.Sub W) : h.res2 R (W.delta H) = U.delta H := rfl

/-- The cocycle identity descends to every closed part. -/
theorem closed (e : H.Coherent) : U.d2 R (U.delta H) = 0 := by
  rw [delta, U.d2_cut, H.closed e, map_zero]

end Closed
end SHIGURE.Ariadne
