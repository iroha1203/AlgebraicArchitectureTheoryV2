import Formal.SHIGURE.Part4.Ariadne.AssemblyFamily

/-! # Existence data at the end of Step 2 of Theorem 11.7

## Implementation notes

Keep the public relation as a subtype of the original edge space.
This exposes its defining cokernel equation even when the relation
is empty. The two tests below contain no private coordinates.
-/

noncomputable section
namespace SHIGURE.Ariadne.Visible
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}

/-- The public equation of a single member. -/
abbrev Values (C : Chart k L H) :=
  ↥(relation (actual k C.lin L C.O C.U H C.fixed))

/-- All internal parameters of a single member. -/
abbrev Hidden (C : Chart k L H) :=
  ↥(internal (actual k C.lin L C.O C.U H C.fixed))

variable (C : J → Chart k L H) (S : Set L.Candidate)

/-- Exactly the public requirements for the chosen permissions. -/
structure Data where
  /-- Membership in the public relation on every member. -/
  z : ∀ i, Values (C i)
  /-- Forbidden candidate names carry the zero value. -/
  zero : ∀ i (d : L.Candidate) (h : d.val ∈ (C i).U.edges), d ∉ S →
    (z i).val.val.val ⟨d.val, h⟩ = 0
  /-- Shared public values agree before any vertex action. -/
  shared : ∀ i j (d : Edge V) (hi : d ∈ (C i).U.edges) (hj : d ∈ (C j).U.edges),
    (z i).val.val.val ⟨d, hi⟩ = (z j).val.val.val ⟨d, hj⟩

/-- Public data and arbitrary private parameters give exactly the strict families. -/
def split : Glue C S ≃ Data C S × (∀ i, Hidden (C i)) where
  toFun a := (⟨fun i => (a.point i).point.1, a.allowed, a.agree⟩, fun i => (a.point i).point.2)
  invFun t := ⟨fun i => ⟨(t.1.z i, t.2 i)⟩, t.1.zero, t.1.shared⟩
  left_inv _ := rfl
  right_inv _ := rfl

end SHIGURE.Ariadne.Visible
