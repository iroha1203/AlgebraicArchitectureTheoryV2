import Formal.SHIGURE.Part4.Ariadne.LocalRepairData

/-! # Recovering edge coordinates of local repairs in Theorem 11.6

## Implementation notes

Take the ratio with the reference lift on every edge. Keeping the ambient
cochain until restriction lets us recover the entire padded family by
`Selection.adjusted`. Extracting coordinates only on the piece would
require a separate extension step to compare operations on ambient paths.
-/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver Piece
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U : Closed K} {H : Frame K R}

namespace LocalRepair

/-- Strong cancellation makes the actual operations determine all local repair data. -/
theorem ext {A B : LocalRepair H P U} (h : A.op = B.op) : A = B := by
  have k : A.lift = B.lift := by
    funext e
    rw [← Repair.lift_iff R, ← A.factor, ← B.factor, h]
  cases A
  cases B
  cases k
  cases h
  rfl

variable (A : LocalRepair H P U)

/-- Reference padding leaves no choice of lift on an omitted edge. -/
theorem lift_out (e : Edge V) (he : e ∉ U.edges) : A.lift e = R.lift e := by
  rw [← Repair.lift_iff R, ← A.factor]
  exact A.outside e he

/-- The two lifts project to the same core, so their ratio lies in the kernel. -/
def ratio (e : Edge V) : (projection p q (X e.2.1)).ker :=
  ⟨A.lift e * (R.lift e)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, A.over, R.over, mul_inv_cancel]⟩

/-- The ambient cochain whose restriction gives the correction on the piece. -/
def coord : R.C1 := fun e => (R.coordinates e.2.1).symm
  (Additive.ofMul ((verticalEquivKer p q _).symm (A.ratio e)))

/-- Inclusion into the vertical group recovers the ratio in its original order. -/
theorem coord_spec (e : Edge V) :
    R.iota (A.coord e) = A.lift e * (R.lift e)⁻¹ := rfl

/-- Acting on the reference lift by the extracted coordinate recovers the local lift. -/
theorem newLift_coord (e : Edge V) : R.newLift A.coord e = A.lift e := by
  change R.iota (A.coord e) * R.lift e = A.lift e
  rw [A.coord_spec, inv_mul_cancel_right]

/-- Reconstruct the padded operations for use in the local face equation. -/
theorem adjusted_coord : R.adjusted A.coord = A.op := by
  funext e
  rw [R.adjusted_eq, A.newLift_coord, A.factor]

/-- The fixed operation condition gives the vanishing required by the relative group. -/
theorem coord_fixed (e : Edge V) (he : e ∈ P.edges) : A.coord e = 0 := by
  rw [← R.adjusted_eq_base, A.adjusted_coord]
  exact A.fixed e he

/-- Padding makes the ambient cochain the zero extension of its restriction. -/
theorem coord_out (e : Edge V) (he : e ∉ U.edges) : A.coord e = 0 := by
  rw [← R.adjusted_eq_base, A.adjusted_coord]
  exact A.outside e he

end LocalRepair
end SHIGURE.Ariadne
