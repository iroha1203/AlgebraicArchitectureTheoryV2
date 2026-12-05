import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedPairRoundtrips
import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointIsoReadout

/-! # Assembly of every actual semantic comma isomorphism

Theorem 7.6 assembles both arrows of an arbitrary comma isomorphism. Its
inverse laws follow by faithfulness and the whole arrow roundtrips.

## Implementation notes

The construction uses the original endpoint arrows of the comma isomorphism;
its inverse is assembled independently. No invertibility of H is required.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.LiteralMixed
open CategoryTheory
variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- Theorem 7.6 assembles every semantic comma isomorphism into an actual mixed isomorphism. -/
def assembleCommaIso (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C') : C ≅ C' where
  hom := assembleCommaHom f D e.hom
  inv := assembleCommaHom f D e.inv
  hom_inv_id := by
    apply comparisonFunctor_map_injective f D
    rw [Functor.map_comp, comparisonFunctor_map_assembleCommaHom,
      comparisonFunctor_map_assembleCommaHom, e.hom_inv_id, Functor.map_id]
  inv_hom_id := by
    apply comparisonFunctor_map_injective f D
    rw [Functor.map_comp, comparisonFunctor_map_assembleCommaHom,
      comparisonFunctor_map_assembleCommaHom, e.inv_hom_id, Functor.map_id]

/-- Whole comma-isomorphism API recovers every original forward and inverse arrow. -/
theorem comparisonFunctor_mapIso_assembleCommaIso (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C') :
    (comparisonFunctor f D).mapIso (assembleCommaIso f D e) = e := by
  apply Iso.ext
  exact comparisonFunctor_map_assembleCommaHom f D e.hom

/-- Whole mixed-isomorphism API recovers every original actual isomorphism. -/
theorem assembleCommaIso_comparisonFunctor_mapIso (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D} (e : C ≅ C') :
    assembleCommaIso f D ((comparisonFunctor f D).mapIso e) = e := by
  apply Iso.ext
  exact assembleCommaHom_comparisonFunctor_map f D e.hom

/-- Forward point API for the assembled isomorphism on every actual mixed sort and value. -/
theorem assembleCommaIso_hom_apply (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C')
    (s : SortName P Q) (x : C.model.obj.carrier s) :
    (FixedModel.Hom.modelHom (assembleCommaIso f D e).hom).hom.onSort s x =
      mixedPairOnSort f D e.hom.left e.hom.right s x :=
  assembleCommaHom_apply f D e.hom s x

/-- Inverse point API retains the independently assembled original inverse endpoint pair. -/
theorem assembleCommaIso_inv_apply (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C')
    (s : SortName P Q) (x : C'.model.obj.carrier s) :
    (FixedModel.Hom.modelHom (assembleCommaIso f D e).inv).hom.onSort s x =
      mixedPairOnSort f D e.inv.left e.inv.right s x :=
  assembleCommaHom_apply f D e.inv s x

/-- The original whole source isomorphism is recovered from an arbitrary assembled comma isomorphism. -/
theorem readSourceIso_assembleCommaIso (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C') :
    readSourceIso f D (assembleCommaIso f D e) = Comma.leftIso e := by
  apply Iso.ext
  exact readSourceMap_assembleCommaHom f D e.hom

/-- The independent whole target isomorphism is recovered from any assembled comma isomorphism. -/
theorem readTargetIso_assembleCommaIso (f : P ⟶ Q) (D : Structure K)
    {C C' : ComparisonFixedModel f D}
    (e : (comparisonFunctor f D).obj C ≅ (comparisonFunctor f D).obj C') :
    readTargetIso f D (assembleCommaIso f D e) = Comma.rightIso e := by
  apply Iso.ext
  exact readTargetMap_assembleCommaHom f D e.hom

end SHIGURE.SemanticChanges.LiteralMixed
