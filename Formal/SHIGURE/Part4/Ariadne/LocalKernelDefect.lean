import Formal.SHIGURE.Part4.Ariadne.LocalKernelNested
import Formal.SHIGURE.Part4.Ariadne.PieceAction

/-! # Local repair equations in Theorem 11.6

## Implementation notes

Restrict the global relative defect along the map of (11.6). Choosing a
new frame on each piece would require comparing its defect with the
global one when computing the connecting homomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.LocalKernel
open CategoryTheory Quiver Piece Operations
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} (P U : Closed K) {R : Selection p q X}
  (H : Frame K R)

/-- The positive defect in (11.6) comes from the frame fixed on `P`. -/
def defect (e : P.Fixed H) : C2 P U R :=
  cut2 P U R (P.defect H e)

/-- Forgetting the fixed condition recovers the local defect of (11.2). -/
theorem defect_val (e : P.Fixed H) : (defect P U H e).val = U.delta H := rfl

/-- The kernel condition for the restricted defect gives the original
face laws on the prescribed intersection in Theorem 11.6. -/
theorem fixed_inter (e : P.Fixed H) : (P.inter U).Fixed H :=
  ((P.inter U).fixed_iff H).mpr (defect P U H e).property

/-- The coherence hypothesis of Lemma 11.3 makes the local relative
defect a cocycle for the connecting map in Theorem 11.6. -/
theorem defect_closed (e : P.Fixed H) (c : H.Coherent) :
    d2 P U R (defect P U H e) = 0 :=
  Subtype.ext (U.closed H c)

/-- Restricting the defect of a larger piece gives the same cochain. -/
theorem res_defect {W : Closed K} (h : U.Sub W) (e : P.Fixed H) :
    res2 P R h (defect P W H e) = defect P U H e := rfl

/-- Relative edge corrections in (11.6) preserve the actual reference
operations on every prescribed edge of the piece. -/
theorem adjusted_fixed (a : C1 P U R) (i : U.edges) (hi : i.val ∈ P.edges) :
    U.adjusted R a.val i.val = R.base i.val := by
  have h : a.val i = 0 :=
    (mem_relative (U := U.edges) (fun e : Edge V => R.A e.2.1) P.edges a.val).mp a.property i hi
  rw [U.adjusted_apply R a.val i, h, R.act_zero, Category.comp_id]

/-- With all candidates allowed in Theorem 11.6, the signed equation
in the kernel imposes exactly the face laws on the adjusted paths. -/
theorem equation_iff (e : P.Fixed H) (a : C1 P U R) :
    d1 P U R a = -defect P U H e ↔
      ∀ f : U.faces, path (U.adjusted R a.val) (K.left f.val) ≫ arrow (H.compare f.val) =
        path (U.adjusted R a.val) (K.right f.val) := by
  rw [U.adjusted_iff H a.val]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

end SHIGURE.Ariadne.LocalKernel
