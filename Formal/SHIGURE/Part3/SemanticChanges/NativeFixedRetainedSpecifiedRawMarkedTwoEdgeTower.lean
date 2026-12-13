import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawMarkedTwoEdgePath
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedSpecifiedRawSupportedNerveCoherence
import Mathlib.Algebra.Algebra.Prod

/-! # Two actual coefficient stages of the original marked path -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked

open CategoryTheory

/-- A second genuine coefficient change out of mod two. -/
abbrev twoProductScalars : CommAlgCat.{0} ℤ := CommAlgCat.of ℤ (ZMod 2 × ZMod 2)

/-- The second coefficient change is the actual diagonal of the mod-two algebra. -/
def twoToProduct : twoScalars ⟶ twoProductScalars :=
  CommAlgCat.ofHom ((AlgHom.id ℤ (ZMod 2)).prod (AlgHom.id ℤ (ZMod 2)))

/-- Setting 7.1 tower example. The pair of distinct residues zero and one witnesses failure of
surjectivity for the second, diagonal map. -/
theorem twoToProduct_not_surjective : ¬ Function.Surjective twoToProduct.hom := by
  intro surjective
  obtain ⟨x, hx⟩ := surjective ((0 : ZMod 2), (1 : ZMod 2))
  change ((x, x) : ZMod 2 × ZMod 2) = (0, 1) at hx
  exact (show (0 : ZMod 2) ≠ 1 by decide)
    ((congrArg Prod.fst hx).symm.trans (congrArg Prod.snd hx))

/-- Both stages of the actual original mod-four path use its original support,
and compare with the direct coefficient image in the common originally supported nerve. -/
def actualSupportedTower :=
  (RawCompletion.supportedRawNerveComposition chosen contexts sharedNames (@kept)
    (@sharedTrees) (@keptRelations) (@keptPartials) fourScalars sourceData fourToTwo twoToProduct 2).app originalPath

/-- Read the original supported comparison on each edge of the same native chain. -/
theorem actualSupportedTower_edge (i j : Fin 3) (h : i ≤ j) :
    type_of% (changeNerveEdge_comparison actualSupportedTower.hom.hom i j h) :=
  changeNerveEdge_comparison actualSupportedTower.hom.hom i j h

end SHIGURE.SemanticChanges.TensorTheory.Specified.NativeTwoEdgeGate.Marked
