import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclExample

/-! # The independent tests on a partial operation: its predicate and its value square -/

noncomputable section
namespace SHIGURE.SheafDecl.Example
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields

variable {P : PrimitivePresentation.{0}} (S : Scheme.{0}) (p : P.signature.Partial)

/-- Use the domain as a relation on the same tuple. -/
theorem relation_contrast [Nonempty S] :
    (relation S (.partialOp p) (profile p).inputs).Pres (X := labels S p) (Y := labels S p)
      (marked S p Set.univ).domain (marked S p Set.univ).domain (fun _ _ => 𝟙 _) ∧
    ¬ (relation S (.partialOp p) (profile p).inputs).Pres (X := labels S p) (Y := labels S p)
      (marked S p Set.univ).domain (marked S p ∅).domain (fun _ _ => 𝟙 _) := by
  refine ⟨(contrast S p).1.choose, fun h => (contrast S p).2 ⟨h, ?_⟩⟩
  ext U x
  rfl

/-- Two total extensions with different values, both constant on the tuple sheaf. -/
def extension (b : Bool) := bundle S p ≫ constantCarrierMap S (fun _ => b)

/-- On this very profile the identity square distinguishes the two total extensions. -/
theorem total_contrast [Nonempty S] :
    (total S (.partialOp p) (profile p)).Pres (X := labels S p) (Y := labels S p)
      (extension S p true) (extension S p true) (fun _ _ => 𝟙 _) ∧
    ¬ (total S (.partialOp p) (profile p)).Pres (X := labels S p) (Y := labels S p)
      (extension S p true) (extension S p false) (fun _ _ => 𝟙 _) := by
  refine ⟨(total S (.partialOp p) (profile p)).identity (X := labels S p) _, fun h => ?_⟩
  let U := op (Over.mk (𝟙 S))
  let x : Assignment (fun _ => LocallyConstant S Bool) (profile p).inputs :=
    ⟨fun _ => LocallyConstant.const S true⟩
  let t := Classical.choice (inferInstance : Nonempty S)
  have he := congrArg (fun f : sheafTuple (slots (labels S p)) (profile p).inputs ⟶
      constantCarrier S Bool => (show LocallyConstant S Bool from f.val.app U x) t) h
  change true = false at he
  cases he

end SHIGURE.SheafDecl.Example
