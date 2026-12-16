import Formal.SHIGURE.Part4.DoubleDescent.SheafSupportCompare
import Formal.SHIGURE.Part1.ContextSelectedSyntax

/-! # The named Laws of a primitive presentation supply actual supported tests -/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Opposite Copying DeclarationContext.Selected DeclFields SheafDecl SheafBridge

universe u
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P} {B : Scheme.{u}}

/-- Read a named Law in the smallest context retaining its declaration.
All free inputs and symbols in both formulas belong to that context. -/
def named (l : P.laws.LawName) : Written P where
  refs := {Declaration.law l}
  statement := selectLaw (P.laws.statement l)
    (Declaration.lawBody_subset_of_mem (SheafBridge.retained (.law l)))

/-- Every retained Law has a single chart containing its entire closed support. -/
theorem named_together (K : DeclarationCover U) :
    SupportCover.Together K (fun l : U.RetainedLaw => (named l.val).refs) :=
  fun l => ⟨K.index l.property, Set.singleton_subset_iff.mpr (K.mem_index l.property)⟩

/-- In particular no additional choice of a witnessing chart is needed to
apply the comparison to the family of all retained named Laws. -/
theorem named_equivalence (B : Scheme.{u}) (K : DeclarationCover U) :
    (checkedComparison (fun l : U.RetainedLaw => condition B (named l.val)) K
      (named_together K)).IsEquivalence :=
  checkedComparison_isEquivalence B (fun l : U.RetainedLaw => named l.val) K (named_together K)

end SHIGURE.SheafSupport
