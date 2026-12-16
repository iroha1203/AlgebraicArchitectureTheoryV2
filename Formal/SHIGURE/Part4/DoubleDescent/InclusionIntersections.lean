import Formal.SHIGURE.Part4.DoubleDescent.InclusionNative
import Formal.SHIGURE.Part4.DoubleDescent.InclusionRecovery

/-! # The Chapter 3 intersections implement Definition 10.2 -/

noncomputable section
namespace SHIGURE.Inclusion.Native
open CategoryTheory DeclarationContext
universe u
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}

/-- The preorder intersections are the literal intersections of declarations. -/
def meets (P : PrimitivePresentation.{u}) : Meets (DeclarationContext P) where
  inter := DeclarationContext.inter
  left := inter_le_left
  right := inter_le_right
  inside := le_inter

/-- Reading just the original binary and triple intersections and
extending back are inverse on the native category's objects. -/
def originalPairs (cover : DeclarationCover U) :
    Data (modelPresheaf P) cover.piece ≃ Pairs (modelPresheaf P) (meets P) cover.piece :=
  pairEquiv _

end SHIGURE.Inclusion.Native
