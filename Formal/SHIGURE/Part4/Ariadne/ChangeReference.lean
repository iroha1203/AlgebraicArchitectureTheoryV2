import Formal.SHIGURE.Part4.Ariadne.RepairInclusion

/-! # Changing the reference lifts in Theorem 11.5

## Implementation notes

The edge cochain is completely unrestricted. It can change the
reference even where the physical operation must stay fixed. All
vertex groups still use the original projection and commutativity
proof, so the coordinate families on the two sides are definitionally
the same. The transport, in contrast, must be proved unchanged.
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

namespace Selection
variable (R : Selection p q X) (a : R.C1)

/-- Select new reference lifts over exactly the same core operations. -/
def rebase : Selection p q X :=
  { R with lift := R.newLift a, over := R.newLift_over a }

/-- The new reference operations are the actual adjusted arrows. -/
theorem rebase_base : (R.rebase a).base = R.adjusted a :=
  funext fun e => (R.adjusted_eq a e).symm

/-- Recompute the path on the new reference operations. -/
theorem rebase_path (c : Path x y) :
    (R.rebase a).path c = R.path c ≫ R.act (R.T a c) := by
  change Operations.path (R.rebase a).base c = _
  rw [R.rebase_base, R.adjusted_path]

/-- Transport along a path is unchanged because the kernel is abelian. -/
theorem rebase_rho (c : Path x y) (b : R.A x) :
    (R.rebase a).rho c b = R.rho c b := by
  symm
  apply (R.rebase a).rho_unique c b
  change (R.rebase a).path c ≫ R.act (R.rho c b) = R.act b ≫ (R.rebase a).path c
  rw [R.rebase_path, Category.assoc, R.act_comm, ← Category.assoc, R.rho_spec, Category.assoc]

/-- A correction in the new coordinates represents the sum in the original ones. -/
theorem rebase_adjusted (h : R.C1) :
    (R.rebase a).adjusted h = R.adjusted (h + a) := by
  funext e
  change (R.rebase a).base e ≫ R.act (h e) = R.base e ≫ R.act ((h + a) e)
  rw [R.rebase_base]
  change (R.base e ≫ R.act (a e)) ≫ R.act (h e) = _
  rw [Category.assoc, Pi.add_apply, R.act_add]

/-- Subtracting the reference shift recovers the very same operations. -/
theorem rebase_sub (h : R.C1) : (R.rebase a).adjusted (h - a) = R.adjusted h := by
  rw [R.rebase_adjusted, sub_add_cancel]

/-- The transported physical constraint is affine, even on a fixed edge. -/
theorem rebase_fixed (h : R.C1) (e : Edge V) :
    (R.rebase a).adjusted h e = R.base e ↔ h e = -a e := by
  rw [R.rebase_adjusted, R.adjusted_eq_base, Pi.add_apply, add_eq_zero_iff_eq_neg]

end Selection
end SHIGURE.Ariadne
