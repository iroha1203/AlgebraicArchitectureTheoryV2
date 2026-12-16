import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclRules
import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclExample

/-! # The value square on the same partial domain in the declaration model -/

noncomputable section
namespace SHIGURE.SheafDecl.Example
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields

variable {P : PrimitivePresentation.{0}} (S : Scheme.{0}) (p : P.signature.Partial)

/-- Keep the specified whole domain but return the other label. -/
def other : PartialValue ((tuples S (profile p).inputs).obj (slots (labels S p)))
    (constantCarrier S Bool) :=
  ⟨(marked S p Set.univ).domain, (marked S p Set.univ).domain.inclusion ≫
    bundle S p ≫ constantCarrierMap S (fun _ => false)⟩

/-- Changing just the domain or just the value destroys preservation. -/
theorem primitive_contrast [Nonempty S] :
    (rules S P (.partialOp p)).Pres (X := labels S p) (Y := labels S p)
      (marked S p Set.univ) (marked S p Set.univ) (fun _ _ => 𝟙 _) ∧
    ¬ (rules S P (.partialOp p)).Pres (X := labels S p) (Y := labels S p)
      (marked S p Set.univ) (marked S p ∅) (fun _ _ => 𝟙 _) ∧
    ¬ (rules S P (.partialOp p)).Pres (X := labels S p) (Y := labels S p)
      (marked S p Set.univ) (other S p) (fun _ _ => 𝟙 _) := by
  refine ⟨(contrast S p).1, (contrast S p).2, ?_⟩
  rintro ⟨_, h⟩
  let U := op (Over.mk (𝟙 S))
  let x : Assignment (fun _ => LocallyConstant S Bool) (profile p).inputs :=
    ⟨fun _ => LocallyConstant.const S true⟩
  have hx := (mem_constantPredicate S Set.univ U ((bundle S p).val.app U x)).mpr
    (fun _ => Set.mem_univ _)
  let z : (marked S p Set.univ).domain.toSheaf.val.obj U := ⟨x, hx⟩
  let t := Classical.choice (inferInstance : Nonempty S)
  have he := congrArg (fun f : (marked S p Set.univ).domain.toSheaf ⟶
      constantCarrier S Bool => (show LocallyConstant S Bool from f.val.app U z) t) h
  change true = false at he
  cases he

end SHIGURE.SheafDecl.Example
