import Formal.SHIGURE.Part4.Ariadne.OmegaEquivalence
import Formal.SHIGURE.Part4.Ariadne.ConnectValue

/-! # The representative of the obstruction in (11.7) -/

noncomputable section
namespace SHIGURE.Ariadne.Omega
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect HomologicalComplex
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}
variable (A : LocalRepair H P U) (B : LocalRepair H P W)

/-- The class when changing the two local repairs is allowed. -/
def obstruction : ObstructionGroup P U W H :=
  project P U W H (overlapClass A B)

/-- The global class recovered by the kernel isomorphism is exactly the defect class. -/
theorem obstruction_value (c : Closed.Covers (pieces U W)) (e : P.Fixed H) (a : H.Coherent) :
    (equivalence P U W H c (obstruction A B)).val = defectClass P H e a :=
  (equivalence_project P U W H c _).trans (Connect.value A B c e a)

end SHIGURE.Ariadne.Omega
