import Formal.SHIGURE.Part4.Ariadne.ChangeDifferential

/-! # Affine constraints under a change of reference in Theorem 11.5

## Implementation notes

The physical constraint is equality to the old reference operation.
In the new coordinates impose the affine equations independently
on fixed edges and forbidden candidates. The changed frame's defect
need not even vanish on the fixed region. Recenter before forming
a relative cocycle.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

/-- Corrections in the changed reference, retaining all the physical constraints. -/
structure Anchored (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (a : R.C1) where
  /-- Coordinates with respect to the shifted reference operations. -/
  h : R.C1
  /-- The face equation uses the actual new defect. -/
  equation : (R.rebase a).d1 K h = -(H.rebase a).delta
  /-- Preserve the old physical reference on the fixed region. -/
  fixed : ∀ e ∈ L.P.edges, h e = -a e
  /-- Preserve each forbidden candidate operation. -/
  forbidden : ∀ e : L.Candidate, e ∉ S → h e.val = -a e.val

variable {a : R.C1}

/-- Reidentification in shifted coordinates uses the same full vertex label. -/
structure AnchoredHom (A B : Anchored H L S a) where
  /-- Vertex cochain of (11.4). -/
  b : L.C0 R S
  /-- The edge displacement is computed with the new reference transport. -/
  target : B.h = A.h + (show R.C1 from (R.rebase a).d0 b.val)

/-- Recentring the affine equation recovers the original signed equation. -/
theorem Frame.recenter (H : Frame K R) (a h : R.C1) :
    (R.rebase a).d1 K h = -(H.rebase a).delta ↔ R.d1 K (h + a) = -H.delta := by
  rw [R.rebase_d1, H.rebase_delta, map_add, neg_add, ← sub_eq_add_neg, eq_sub_iff_add_eq]

/-- The affine coordinates are determined by their underlying edge values. -/
theorem Anchored.ext {A B : Anchored H L S a} (h : A.h = B.h) : A = B := by
  cases A
  cases B
  cases h
  rfl

/-- Recenter the edge cochain, returning to the original solution. -/
def Anchored.restore (A : Anchored H L S a) : Solution H L S where
  h := ⟨A.h + a, (L.mem_C1 R S _).mpr (by
    constructor
    · change L.P.cut1 R (A.h + a) = 0
      funext e
      change A.h e.val + a e.val = 0
      rw [A.fixed _ e.property, neg_add_cancel]
    · intro e he
      rw [Pi.add_apply, A.forbidden e he, neg_add_cancel])⟩
  equation := (H.recenter a A.h).mp A.equation

/-- The coordinate change of Theorem 11.5 subtracts the reference shift. -/
def Solution.anchor (a : R.C1) (A : Solution H L S) : Anchored H L S a where
  h := A.h.val - a
  equation := (H.recenter _ _).mpr (by rw [sub_add_cancel]; exact A.equation)
  fixed e he := by
    have z : A.h.val e = 0 := congrFun (show L.P.cut1 R A.h.val = 0 from A.h.property.1) ⟨e, he⟩
    rw [Pi.sub_apply, z, zero_sub]
  forbidden e he := by rw [Pi.sub_apply, A.h.property.2 e he, zero_sub]

/-- The two coordinate changes are inverse on all admissible corrections. -/
def anchorEquiv (H : Frame K R) (L : Layout K) (S : Set L.Candidate) (a : R.C1) :
    Solution H L S ≃ Anchored H L S a where
  toFun := Solution.anchor a
  invFun := Anchored.restore
  left_inv A := Solution.ext (Subtype.ext (sub_add_cancel A.h.val a))
  right_inv A := Anchored.ext (add_sub_cancel_right A.h a)

end SHIGURE.Ariadne
