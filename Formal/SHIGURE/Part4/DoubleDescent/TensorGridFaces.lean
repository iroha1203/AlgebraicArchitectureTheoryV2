import Formal.SHIGURE.Part4.DoubleDescent.TensorGridCells

/-! # Matching the two restrictions in the tensor case of Theorem 10.6

## Implementation notes

Both restrictions act on the canonically isomorphic local structures and corresponding maps. For their
transitions use the two comparison squares, one in the category of
coefficient transitions and one on the declaration data at each coefficient chart.
This only compares restrictions of a given global model and therefore
does not assume that the two reconstructions agree.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- The standard identification preserves both families of transitions in (10.1). -/
def faces : Transition.Grid.Faces (coeffStage C K) (declStage C K) where
  iso := cellsIso C K
  horizontal X := by
    funext i a
    exact congrFun (congrFun (((DomainCover.Nerve.jointExchange C K).hom.app X).comm) i) a
  vertical X := by
    funext z a
    exact congrFun (((baseCompareIso K (C.f a)).inv.app X).comm) z

/-- The restriction to the checked double family is an equivalence, including on
all noninvertible structure maps. -/
theorem restrict_equiv : (coeffStage C K).restrict.IsEquivalence :=
  (coeffStage C K).restrict_isEquivalence

end SHIGURE.TensorGrid
