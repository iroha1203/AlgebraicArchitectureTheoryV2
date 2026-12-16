import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionData
import Formal.SHIGURE.Part4.DoubleDescent.TensorCoverModels
import Formal.SHIGURE.Part2.Families.StructuredDescent

/-! # Tensor restriction as a change of coefficient diagrams in Theorem 10.6

## Implementation notes

Use the comparison of Part II on the original tensor structures and
all linear maps. Its components on the carriers are identities, so
both coherence equations are the corresponding module comparisons.
This also applies to the auxiliary sorts of an expanded signature.
-/

noncomputable section
namespace SHIGURE.TensorDomains
open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies
universe u v w t a b c d
variable {σ τ : Signature.{u}} (n : SignatureNames σ τ)

open CoeffPairs.Nerve

/-- The coherent restriction of tensor models in Definition 10.4, before
imposing the domain tests or any additional Laws. -/
def diagramCut : DiagramRestriction (TensorCover.models τ) (TensorCover.models σ) where
  cut X := quasiCoherentSchemeStructureRestrictionFunctor n X
  exchange f := schemeStructureRestrictionPullbackIso n f
  unit A := by
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    exact Category.id_comp _
  comp f g A := by
    apply ObjectProperty.hom_ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    change (Scheme.Modules.pullback g).map (𝟙 _) ≫ 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [(Scheme.Modules.pullback g).map_id, Category.id_comp, Category.id_comp,
      Category.comp_id]
    rfl

end SHIGURE.TensorDomains
