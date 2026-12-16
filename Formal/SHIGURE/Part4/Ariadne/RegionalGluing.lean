import Formal.SHIGURE.Part4.Ariadne.RegionalScope
import Formal.SHIGURE.Part4.Ariadne.RegionalObjects

/-! # Reassembling permitted repairs on a regional cover in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Regional
open CategoryTheory Quiver Piece
universe l u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P W : Closed K} {H : Frame K R} {L : Layout K} {J : Type l}
  (U : J → Closed K) (c : Closed.union U = W)

/-- The unscoped gluing satisfies exactly the prohibitions that hold
on every member. It is still unique as a repair with actual lifts. -/
theorem glue_allowed (S : Set L.Candidate) (A : ∀ i, LocalRepair H L.P (U i))
    (ha : ∀ i, Allowed L S (A i))
    (h : ∀ i j (e : Edge V) (hi : e ∈ (U i).edges) (hj : e ∈ (U j).edges),
      (A i).solve.h.val ⟨e, hi⟩ = (A j).solve.h.val ⟨e, hj⟩) :
    ∃! a : LocalRepair H L.P W, Allowed L S a ∧ ∀ i, a.restrict (inside U c i) = A i := by
  obtain ⟨d, hd, hu⟩ := glue_repairs U c A h
  refine ⟨d, ⟨(allowed_iff U c S d).mpr ?_, hd⟩, fun a he => hu a he.2⟩
  intro i
  rw [hd]
  exact ha i

open Assembly
universe o
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)] {S : Set L.Candidate}

/-- A strict family restores all actual operations on the parent without
assuming it covers the ambient cells. -/
theorem glue_family (C : J → Chart k L H)
    (outside : ∀ i j, j ≠ i → (C j).U.edges ⊆ (C i).O)
    (hc : Closed.union (fun i => (C i).U) = W) (a : Glue C S) :
    ∃! D : LocalRepair H L.P W, Allowed L S D ∧
      ∀ i, D.restrict (inside _ hc i) = (C i).get.obj (a.point i) :=
  glue_allowed _ hc S (fun i => (C i).get.obj (a.point i))
    (fun i => (public_allowed S (C i) (a.point i)).mp (a.allowed i))
    ((agree_iff C outside _).mp a.agree)

end SHIGURE.Ariadne.Regional
