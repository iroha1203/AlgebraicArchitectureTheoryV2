import Formal.SHIGURE.Part4.Ariadne.OmegaKernel
import Formal.SHIGURE.Part4.Ariadne.OmegaRange

/-! # The obstruction group as a kernel in Theorem 11.6 -/

noncomputable section
namespace SHIGURE.Ariadne.Omega
open CategoryTheory Quiver Limits LocalKernel Mayer Gap Connect HomologicalComplex
universe o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {P U W Z : Closed K} {H : Frame K R} {L : Layout K}
variable (P U W : Closed K) (H : Frame K R) (c : Closed.Covers (pieces U W))

/-- The first isomorphism theorem for the actual connecting map of (11.6). -/
def equivalence : ObstructionGroup P U W H ≃+ (restrictions P U W H).ker :=
  (QuotientAddGroup.quotientAddEquivOfEq (kernel_eq P U W H c).symm).trans
    ((QuotientAddGroup.quotientKerEquivRange (connecting P U W H c).hom).trans
      (AddEquiv.addSubgroupCongr (range_eq P U W H c)))

/-- On a representative, the isomorphism is the connecting morphism itself. -/
theorem equivalence_project (x : (complex P (U.inter W) H).homology 1) :
    (equivalence P U W H c (project P U W H x)).val = connecting P U W H c x := rfl

end SHIGURE.Ariadne.Omega
