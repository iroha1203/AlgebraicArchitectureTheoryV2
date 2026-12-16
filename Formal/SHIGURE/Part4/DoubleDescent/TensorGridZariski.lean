import Formal.SHIGURE.Part4.DoubleDescent.TensorGridComparison

/-! # Both descent orders on the original Zariski family in Theorem 10.6

## Implementation notes

Only change the proof of the covering property. The index, the
schemes and the maps of the given open cover are unchanged, so the
two reconstructions and the comparison have the same local markings.
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (O : Scheme.OpenCover.{v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- The open-cover case uses the original tensor models at every chart. -/
theorem zariski_chart (A : Whole S U) (i : K.Index) (a : O.I₀) :
    (((coeffStage (effectiveOpenCoverAsFppf O) K).restrict.obj A).obj.obj i a) =
      (DomainCover.pull (signature (K.piece i)) (O.f a)).obj ((keep (K.subset i) S).obj A) := rfl

/-- Unique comparison of the two marked objects for a Zariski cover in Theorem 10.6. -/
theorem zariski_unique (X : Double (effectiveOpenCoverAsFppf O) K) :
    let F := effectiveOpenCoverAsFppf O
    ∃! g : (UC F K X).obj ≅ (CU F K X).obj,
      ((coeffStage F K).restrict.map g.hom).hom.app ≫
        (CU F K X).localIso.hom.hom.app = (UC F K X).localIso.hom.hom.app :=
  unique (effectiveOpenCoverAsFppf O) K X

end SHIGURE.TensorGrid
