import Formal.SHIGURE.Part4.Ariadne.GapClass
import Formal.SHIGURE.Part4.Ariadne.GapComparison
import Formal.SHIGURE.Part4.Ariadne.LocalKernelComplex

/-! # The first cohomology test for the two specified repairs in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Gap
open CategoryTheory Quiver Limits
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}
variable (A : LocalRepair H P U) (B : LocalRepair H P W)

/-- Closure in the native complex used for the long exact sequence. -/
theorem native_closed :
    (LocalKernel.complex P (U.inter W) H).d 1 2 (ULift.up (z A B)) = 0 := by
  rw [LocalKernel.complex_d P (U.inter W) H 1]
  exact congrArg ULift.up (z_closed A B)

/-- The class before quotienting by changes of local repairs. -/
def overlapClass : (LocalKernel.complex P (U.inter W) H).homology 1 :=
  cls _ 1 (ULift.up (z A B)) (native_closed A B)

/-- Two specified local repairs can be identified on the overlap precisely
when the signed difference vanishes in relative first cohomology. -/
theorem reident_iff :
    Nonempty (A.restrict (U.inter_left W) ⟶ B.restrict (U.inter_right W)) ↔
      overlapClass A B = 0 := by
  rw [arrow_iff, overlapClass, cls_zero_iff _ 0, LocalKernel.complex_d _ _ _ 0]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨ULift.up v, congrArg ULift.up hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v.down, congrArg ULift.down hv⟩

end SHIGURE.Ariadne.Gap
