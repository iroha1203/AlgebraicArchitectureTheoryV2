import Formal.SHIGURE.Part4.DoubleDescent.SheafDeclPredicates
import Formal.SHIGURE.Part2.Realizations.ConstantStructures

/-! # A constant partial value cannot override a smaller domain -/

noncomputable section
namespace SHIGURE.SheafDecl.Example
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields

variable {P : PrimitivePresentation.{0}} (S : Scheme.{0}) (p : P.signature.Partial)

/-- Use the actual profile of the retained symbol. -/
abbrev profile := (signature (scope (P := P) (.partialOp p))).partialArity
  ⟨p, DeclarationContext.subset_closure _ (Set.mem_singleton _)⟩

/-- All the sorts of this profile have two constant labels. -/
abbrev labels : Family (ZariskiSheaf S) (scope (P := P) (.partialOp p)) :=
  fun _ _ => constantCarrier S Bool

/-- Bundle the labels at all the input positions, including the empty tuple. -/
abbrev bundle :=
  constantTupleMap S (fun _ => Bool) (profile p).inputs

/-- Both interpretations restrict the same total constant map to their domain. -/
def marked (A : Set (Assignment (fun _ => Bool) (profile p).inputs)) :
    PartialValue ((tuples S (profile p).inputs).obj (slots (labels S p))) (constantCarrier S Bool) where
  domain := (constantPredicate S A).preimage (bundle S p)
  value := ((constantPredicate S A).preimage (bundle S p)).inclusion ≫
    bundle S p ≫ constantCarrierMap S (fun _ => true)

/-- The identity preserves the everywhere-defined operation but cannot send it
to the nowhere-defined one over a nonempty base. -/
theorem contrast [Nonempty S] :
    (partialOp S (.partialOp p) (profile p)).Pres (X := labels S p) (Y := labels S p)
      (marked S p Set.univ) (marked S p Set.univ) (fun _ _ => 𝟙 _) ∧
    ¬ (partialOp S (.partialOp p) (profile p)).Pres (X := labels S p) (Y := labels S p)
      (marked S p Set.univ) (marked S p ∅) (fun _ _ => 𝟙 _) := by
  refine ⟨(partialOp S (.partialOp p) (profile p)).identity (X := labels S p) _, ?_⟩
  rintro ⟨h, _⟩
  let U := op (Over.mk (𝟙 S))
  let x : Assignment (fun _ => LocallyConstant S Bool) (profile p).inputs :=
    ⟨fun _ => LocallyConstant.const S true⟩
  have hx := (mem_constantPredicate S Set.univ U ((bundle S p).val.app U x)).mpr
    (fun _ => Set.mem_univ _)
  have hy := h U (show x ∈ (marked S p Set.univ).domain.carrier.obj U from hx)
  exact (mem_constantPredicate S ∅ U ((bundle S p).val.app U x)).mp hy
    (Classical.choice (inferInstance : Nonempty S))

end SHIGURE.SheafDecl.Example
