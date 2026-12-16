import Formal.SHIGURE.Part4.Ariadne.RepairRecovery
import Formal.SHIGURE.Part4.Ariadne.ActionLawFaces
import Formal.SHIGURE.Part4.Ariadne.ActionLawSupport

/-! # Reading all regular targets in Proposition 11.5a from their origins -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionData
variable {op : ActiveOps R.A}

/-- Reading an admissible operation recovers its scope and every signed equation. -/
def Allowed.solution (a : Allowed H L S op) : Solution H L S where
  h := ⟨read R op, a.pinned.support R L S⟩
  equation := (laws_iff H op a.equivariant).mp a.laws

/-- Reconstruct a family of named operations satisfying all the primitive tests. -/
theorem allowed_affine (s : Solution H L S) : Allowed H L S (affine R s.h.val) :=
  ⟨affine_equivariant R _, (affine_laws_iff H _).mpr s.equation,
    (affine_pinned_iff R L S _).mpr s.h.property⟩

/-- No choice of values away from the origins is lost in the extraction. -/
theorem Allowed.restore (a : Allowed H L S op) : affine R a.solution.h.val = op :=
  affine_read R op a.equivariant

/-- Extracting the origins of the reconstructed operations returns the same solution. -/
theorem solution_affine (s : Solution H L S) : (allowed_affine s).solution = s :=
  Solution.ext (Subtype.ext (read_affine R s.h.val))

/-- Evaluation at zero accounts for exactly the admissible regular operations. -/
def allowedEquiv (H : Frame K R) (L : Layout K) (S : Set L.Candidate) :
    {op : ActiveOps R.A // Allowed H L S op} ≃ Solution H L S where
  toFun a := a.property.solution
  invFun s := ⟨affine R s.h.val, allowed_affine s⟩
  left_inv a := Subtype.ext a.property.restore
  right_inv := solution_affine

end ActionData
end SHIGURE.Ariadne
