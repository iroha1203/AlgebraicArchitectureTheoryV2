import Formal.SHIGURE.Part4.Ariadne.CycleLocalShift

/-! # Every comparison on a single edge in Example 11.16 -/

noncomputable section
namespace SHIGURE.Ariadne.RoundTrip
open AffineTower Quiver

open CategoryTheory Piece
variable (T : A ≃ₗ[F] A) (S : Set design.Candidate) (i : Bool)
local notation "R" => ops T
local notation "D" => selection R R
local notation "U" => part i

/-- The two input labels are read without change. -/
theorem read_endpoints (s t : A) (x : Vertex) :
    readAt T i (endpoints T i s t) x = labels s t x :=
  (label R R x).apply_symm_apply _

/-- Giving the translation at t gives a unique solution of the square. -/
def sideTranslation (a b : Side T S i) : (a.obj.solve ⟶ b.obj.solve) ≃ A where
  toFun v := readAt T i v.value .t
  invFun t := ⟨endpoints T i (sourceShift T S i a b t) t, by
    rw [target_iff, read_endpoints, read_endpoints]
    rfl⟩
  left_inv v := by
    apply LocalTranslation.ext
    apply Subtype.ext
    funext x
    apply (label R R x.val).injective
    change readAt T i (endpoints T i _ _) x.val = readAt T i v.value x.val
    rw [read_endpoints]
    rcases x with ⟨x,h⟩
    cases x
    · exact ((target_iff T S i a b _).mp v.target).symm
    · rfl
  right_inv t := read_endpoints T i _ t .t

/-- Read all actual local comparisons by the translation at the shared vertex t. -/
def sideHom (a b : Side T S i) : (a ⟶ b) ≃ A :=
  ((ObjectProperty.fullyFaithfulι (permitted T S (part i))).homEquiv.trans
    (localReidentEquiv a.obj b.obj)).trans (sideTranslation T S i a b)

/-- This parameter is the original translation at t. -/
theorem side_read (a b : Side T S i) (g : a ⟶ b) :
    sideHom T S i a b g = vector (g.hom.app ⟨.t,trivial⟩) := rfl

end SHIGURE.Ariadne.RoundTrip
