import Formal.SHIGURE.Part4.Ariadne.RepairRealize

/-! # Recovering cochains from the lifts of Theorem 11.5

## Implementation notes

Strong opcartesianness over the composite makes the lift recoverable
from the actual operation. The difference with the reference lift
is first taken in the full vertical group, before identifying the
projection kernel with the abelian group of cochain coordinates.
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

namespace Repair

/-- Two possible lifts act identically on an original edge precisely
when they are the same vertical automorphism. -/
theorem lift_iff (R : Selection p q X) (e : Edge V) (a b : Vertical (p ⋙ q) (X e.2.1)) :
    R.original e ≫ arrow a = R.original e ≫ arrow b ↔ a = b :=
  ⟨Strong.cancel_vertical (R.strong e), fun h => by rw [h]⟩

/-- The operations alone determine the repair, including all lifts. -/
theorem ext {A B : Repair H L S} (h : A.op = B.op) : A = B := by
  have k : A.lift = B.lift := by
    funext e
    rw [← lift_iff R, ← A.factor, ← B.factor, h]
  cases A
  cases B
  cases k
  cases h
  rfl

variable (A : Repair H L S)

/-- The ratio of lifts lies in the actual projection kernel. -/
def ratio (e : Edge V) : (projection p q (X e.2.1)).ker :=
  ⟨A.lift e * (R.lift e)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, A.over, R.over, mul_inv_cancel]⟩

/-- Extract the edge coordinate of an actual repair. -/
def coord : R.C1 := fun e => (R.coordinates e.2.1).symm
  (Additive.ofMul ((verticalEquivKer p q _).symm (A.ratio e)))

/-- The extracted coordinate acts by the ratio of lifts. -/
theorem coord_spec (e : Edge V) :
    R.iota (A.coord e) = A.lift e * (R.lift e)⁻¹ := rfl

/-- These coordinates recover the original lifts. -/
theorem newLift_coord (e : Edge V) : R.newLift A.coord e = A.lift e := by
  change R.iota (A.coord e) * R.lift e = A.lift e
  rw [A.coord_spec, inv_mul_cancel_right]

/-- They also recover the original edge operations. -/
theorem adjusted_coord : R.adjusted A.coord = A.op := by
  funext e
  rw [R.adjusted_eq, A.newLift_coord, A.factor]

/-- Every coordinate is detected by the operation on its own edge. -/
theorem coord_unique (h : R.C1) (a : R.adjusted h = A.op) : h = A.coord := by
  rw [← A.adjusted_coord] at a
  funext e
  exact R.cancel_act (Strong.first (R.base_strong e) (R.base_projected e)) (congrFun a e)

end Repair
end SHIGURE.Ariadne
