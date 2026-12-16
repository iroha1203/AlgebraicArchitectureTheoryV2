import Formal.SHIGURE.Part4.Ariadne.RegionalData
import Formal.SHIGURE.Part4.Ariadne.AssemblyCompare

/-! # Checking regional permissions in public coordinates in Theorem 11.7 -/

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
variable (L : Layout K) (S : Set L.Candidate)

/-- All local arrows between permitted repairs, before coordinates are chosen. -/
abbrev Scoped (H : Frame K R) (L : Layout K) (W : Closed K) (S : Set L.Candidate) :=
  ObjectProperty.FullSubcategory (Allowed (H := H) (W := W) L S)

/-- An edge that is absent from the region is already padded by the
reference operation. The remaining forbidden edges must have zero correction. -/
theorem allowed_coord (A : LocalRepair H L.P W) :
    Allowed L S A ↔ ∀ d : L.Candidate, d ∉ S → A.coord d.val = 0 := by
  constructor
  · intro h d hn
    by_cases hd : d.val ∈ W.edges
    · rw [← R.adjusted_eq_base, A.adjusted_coord]
      exact h d hd hn
    · exact A.coord_out d.val hd
  · intro h d _ hn
    rw [← A.adjusted_coord, R.adjusted_eq_base]
    exact h d hn

open Assembly
universe o
variable {k : Type o} [Field k] [∀ x, Module k (R.A x)] {L}

/-- The public test is equivalent to permission on the actual region. -/
theorem public_allowed (C : Chart k L H) (a : C.Obj) :
    C.Allowed S a ↔ Allowed L S (C.get.obj a) := by
  rw [C.allowed_iff]
  unfold Allowed
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  rw [← (C.get.obj a).adjusted_coord, R.adjusted_eq_base]
  rfl

/-- Encoding a region preserves and reflects all prohibitions. -/
theorem put_allowed (C : Chart k L H) (A : LocalRepair H L.P C.U) :
    C.Allowed S (C.put.obj A) ↔ Allowed L S A := by
  rw [public_allowed, C.get_put]

end SHIGURE.Ariadne.Regional
