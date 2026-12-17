import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalEquiv
import Formal.SHIGURE.Part4.Ariadne.SubdivisionLocalFace
import Formal.SHIGURE.Part4.Ariadne.LocalRepairRecovery

/-! # The local solutions and repairs of Theorem 11.12 -/

noncomputable section
namespace SHIGURE.Ariadne.Subdivision
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {R : Selection p q X} {e : Edge V} {K : Cells.{u,v,s,r} V}
  {x y z : V}

namespace Factor
open Piece
variable (F : Factor R e) (L : Layout K) (h : e ∈ L.always) (U : Closed K)

variable (H : Frame K R)

/-- All local solutions are obtained by keeping the old solution
and choosing precisely one parameter in the pieces using the edge. -/
def localSolutions :
    LocalSolution (F.frame H) (layout e L).P (part e U) ≃
      LocalSolution H L.P U × F.parameter U where
  toFun a := (⟨F.foldLocal L h U a.h, (F.fold_equation L h U H _).mp a.equation⟩,
    F.firstLocal L U a.h)
  invFun p := ⟨F.unfoldLocal L h U p.1.h p.2, by
    apply (F.fold_equation L h U H _).mpr
    have eq : F.foldLocal L h U (F.unfoldLocal L h U p.1.h p.2) = p.1.h :=
      congrArg Prod.fst (F.fold_unfold L h U p.1.h p.2)
    rw [eq]
    exact p.1.equation⟩
  left_inv a := LocalSolution.ext (F.unfold_fold L h U a.h)
  right_inv p := by
    have old := congrArg Prod.fst (F.fold_unfold L h U p.1.h p.2)
    have new := congrArg Prod.snd (F.fold_unfold L h U p.1.h p.2)
    exact Prod.ext (LocalSolution.ext old) new

/-- Compare the operations themselves through the local classification
of Theorem 11.6, including the reference padding outside the piece. -/
def localRepairs :
    LocalRepair (F.frame H) (layout e L).P (part e U) ≃
      LocalRepair H L.P U × F.parameter U :=
  (localRepairEquiv _ _ _).trans ((F.localSolutions L h U H).trans
    ((localRepairEquiv _ _ _).symm.prodCongr (Equiv.refl _)))

/-- The unchanged edges have their old values in both coordinate systems. -/
theorem fold_keep (a : LocalKernel.C1 (layout e L).P (part e U) F.selection) (b : Rest e) (hb : b.val ∈ U.edges) :
    (F.foldLocal L h U a).val ⟨b.val, hb⟩ = a.val ⟨keep e b, hb⟩ :=
  (F.collapse_keep (extend _ (part e U).edges a.val) b).trans
    (extend_mem _ _ (i := keep e b) hb)

end Factor

end SHIGURE.Ariadne.Subdivision
