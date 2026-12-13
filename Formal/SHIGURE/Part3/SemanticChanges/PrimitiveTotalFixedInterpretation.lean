import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalComparisonGroupoid
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalComparisons

/-! # Fixed-interpretation comparisons in the whole primitive groupoid

Construction 7.5 at any actual interpretation maps into Theorem 7.6's
changing-theory groupoid. Every original model and primitive carrier value
is retained. The two original comparison isomorphisms are sent through the
existing fiber inclusions; the total square is derived from their primitive
pointwise square.

## Implementation notes

The functor is constructed with actual fiber-inclusion isomorphisms and
`Arrow.isoMk`, rather than accepting a total-square certificate. The separate
raw comparison exposes identity theory isomorphisms and both whole state
isomorphisms, including the identity-pullback transport. The raw description
is compared with the whole actual map using the existing four-component
classification. Its Hom type allows additional changing-theory comparisons.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}} {i : Interpretation S T}

/-- Theorem 7.6 endpoint helper. Reverse the identity pullback equality at a model to type its state
isomorphism over the identity theory arrow. -/
def primitiveIdentityStateIso (R : Theory.{u}) (A : Model R) :
    A ≅ (Theory.modelPullback (𝟙 R)).obj A :=
  eqToIso (congrArg (fun F : Model R ⥤ Model R => F.obj A)
    (Theory.modelPullback_id R)).symm

/-- The identity-theory raw endpoint is exactly the existing fiber inclusion,
including its identity-pullback transport. -/
theorem primitiveIdentityEndpoint_toIso {R : Theory.{u}} {A B : Model R}
    (a : A ≅ B) :
    (TotalEndpointIso.toIso (F := setTheorySemantics)
      (X := TotalModel.ofModel R A) (Y := TotalModel.ofModel R B)
      ⟨Iso.refl R, a ≪≫ primitiveIdentityStateIso R B⟩) =
      (HasFibers.ι (p := TotalModel.projection) R).mapIso a := by
  apply Iso.ext
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    ((TotalEndpointIso.toIso (F := setTheorySemantics)
      (X := TotalModel.ofModel R A) (Y := TotalModel.ofModel R B)
      ⟨Iso.refl R, a ≪≫ primitiveIdentityStateIso R B⟩).hom)
    (((HasFibers.ι (p := TotalModel.projection) R).mapIso a).hom) rfl
  simp only [eqToHom_refl, Category.comp_id]
  change a.hom ≫ (primitiveIdentityStateIso R B).hom =
    a.hom ≫ TotalModel.state (𝟙 (TotalModel.ofModel R B))
  rw [TotalModel.state_id]
  rfl

/-- Insert the original models and primitive map at any fixed actual interpretation. -/
def fixedPrimitiveObject (X : PrimitiveComparisonGroupoid i) :
    PrimitiveTotalComparisonGroupoid.{u} := PrimitiveChangeObject.mk i X.comparison

/-- Object insertion retains the whole original primitive total arrow. -/
theorem fixedPrimitiveObject_comparison (X : PrimitiveComparisonGroupoid i) :
    (fixedPrimitiveObject X).comparison = X.comparison.toTotalHom := rfl

/-- Object insertion retains every original primitive carrier value. -/
theorem fixedPrimitiveObject_apply (X : PrimitiveComparisonGroupoid i)
    (s : S.signature.SortType) (x : X.source.obj.carrier s) :
    (TotalModel.state (fixedPrimitiveObject X).comparison).hom.onSort s x =
      X.comparison.onSort s x := rfl

/-- Construction 7.5 generates the actual Arrow comparison from its original
endpoint isomorphisms and pointwise square, with no additional certificate. -/
def fixedPrimitiveArrowIso {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    (fixedPrimitiveObject X).toArrow ≅ (fixedPrimitiveObject Y).toArrow :=
  Arrow.isoMk
    ((HasFibers.ι (p := TotalModel.projection) S).mapIso c.sourceIso)
    ((HasFibers.ι (p := TotalModel.projection) T).mapIso c.targetIso)
    (primitiveComparison_total_square c)

/-- Theorem 7.6 source projection. Including the fixed comparison in the total arrow category sends
its source isomorphism through the source fiber inclusion. -/
theorem fixedPrimitiveArrowIso_source {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    Comma.leftIso (fixedPrimitiveArrowIso c) =
      (HasFibers.ι (p := TotalModel.projection) S).mapIso c.sourceIso := by
  apply Iso.ext
  rfl

/-- Theorem 7.6 target projection. The target fiber inclusion independently recovers the second
endpoint of the induced total comparison square. -/
theorem fixedPrimitiveArrowIso_target {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    Comma.rightIso (fixedPrimitiveArrowIso c) =
      (HasFibers.ι (p := TotalModel.projection) T).mapIso c.targetIso := by
  apply Iso.ext
  rfl

/-- Every fixed-interpretation comparison maps to the whole primitive groupoid.
Its identity and composition laws follow from the existing inclusion functors. -/
def fixedPrimitiveFunctor (i : Interpretation S T) :
    PrimitiveComparisonGroupoid i ⥤ PrimitiveTotalComparisonGroupoid.{u} where
  obj := fixedPrimitiveObject
  map f := InducedCategory.homMk ⟨fixedPrimitiveArrowIso (PrimitiveComparison.ofHom f)⟩
  map_id X := by
    apply InducedCategory.hom_ext
    apply CoreHom.ext
    apply Iso.ext
    apply Arrow.hom_ext
    · change (HasFibers.ι (p := TotalModel.projection) S).map (𝟙 X.source) = 𝟙 _
      exact (HasFibers.ι (p := TotalModel.projection) S).map_id X.source
    · change (HasFibers.ι (p := TotalModel.projection) T).map (𝟙 X.target) = 𝟙 _
      exact (HasFibers.ι (p := TotalModel.projection) T).map_id X.target
  map_comp f g := by
    apply InducedCategory.hom_ext
    apply CoreHom.ext
    apply Iso.ext
    apply Arrow.hom_ext
    · change (HasFibers.ι (p := TotalModel.projection) S).map
          (f.hom.iso.hom.left ≫ g.hom.iso.hom.left) = _
      exact (HasFibers.ι (p := TotalModel.projection) S).map_comp _ _
    · change (HasFibers.ι (p := TotalModel.projection) T).map
          (f.hom.iso.hom.right ≫ g.hom.iso.hom.right) = _
      exact (HasFibers.ι (p := TotalModel.projection) T).map_comp _ _

/-- The evaluated functor map is concretely the Arrow isomorphism generated from the original input. -/
theorem fixedPrimitiveFunctor_map_iso {X Y : PrimitiveComparisonGroupoid i} (f : X ⟶ Y) :
    ((fixedPrimitiveFunctor i ⋙ primitiveTotalComparisonFunctor).map f).iso =
      fixedPrimitiveArrowIso (PrimitiveComparison.ofHom f) := rfl

/-- The four independent components of a fixed comparison: identity theories,
with the original endpoint comparisons transported by the actual inverse units. -/
def fixedPrimitiveData {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    SetTotalComparisonData (fixedPrimitiveObject X).sourceTotal
      (fixedPrimitiveObject X).targetTotal (fixedPrimitiveObject Y).sourceTotal
      (fixedPrimitiveObject Y).targetTotal :=
  ⟨Iso.refl S, Iso.refl T,
    c.sourceIso ≪≫ primitiveIdentityStateIso S Y.source,
    c.targetIso ≪≫ primitiveIdentityStateIso T Y.target⟩

/-- Both raw equations are generated from the original primitive square.
This connects fixed-interpretation input to the independent four-isomorphism API. -/
def fixedPrimitiveRawComparison {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    PrimitiveTotalComparison (fixedPrimitiveObject X) (fixedPrimitiveObject Y) := by
  refine ⟨fixedPrimitiveData c, ((fixedPrimitiveData c).square_iff _ _).2 ?_⟩
  change (TotalEndpointIso.toIso (F := setTheorySemantics)
      ⟨Iso.refl S, c.sourceIso ≪≫ primitiveIdentityStateIso S Y.source⟩).hom ≫
        Y.comparison.toTotalHom = X.comparison.toTotalHom ≫
      (TotalEndpointIso.toIso (F := setTheorySemantics)
        ⟨Iso.refl T, c.targetIso ≪≫ primitiveIdentityStateIso T Y.target⟩).hom
  rw [primitiveIdentityEndpoint_toIso, primitiveIdentityEndpoint_toIso]
  exact primitiveComparison_total_square c

/-- The raw four-component comparison evaluates to the same whole actual Arrow isomorphism. -/
theorem fixedPrimitiveRawComparison_iso {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    (fixedPrimitiveRawComparison c).toHom.hom.iso = fixedPrimitiveArrowIso c := by
  apply Iso.ext
  apply Arrow.hom_ext
  · exact congrArg Iso.hom (primitiveIdentityEndpoint_toIso c.sourceIso)
  · exact congrArg Iso.hom (primitiveIdentityEndpoint_toIso c.targetIso)

/-- Raw classification and the fixed functor agree on the whole map, retaining all four components. -/
theorem fixedPrimitiveRawComparison_toHom {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    (fixedPrimitiveRawComparison c).toHom = (fixedPrimitiveFunctor i).map c.toHom := by
  apply InducedCategory.hom_ext
  apply CoreHom.ext
  rw [fixedPrimitiveRawComparison_iso]
  change fixedPrimitiveArrowIso c =
    fixedPrimitiveArrowIso (PrimitiveComparison.ofHom c.toHom)
  rw [PrimitiveComparison.ofHom_toHom]

/-- Recovering raw data after the fixed functor retains the original independent four-component input. -/
theorem fixedPrimitiveFunctor_ofHom {X Y : PrimitiveComparisonGroupoid i} (f : X ⟶ Y) :
    PrimitiveTotalComparison.ofHom ((fixedPrimitiveFunctor i).map f) =
      fixedPrimitiveRawComparison (PrimitiveComparison.ofHom f) := by
  apply (PrimitiveTotalComparison.homEquiv _ _).injective
  change (PrimitiveTotalComparison.ofHom ((fixedPrimitiveFunctor i).map f)).toHom =
    (fixedPrimitiveRawComparison (PrimitiveComparison.ofHom f)).toHom
  rw [PrimitiveTotalComparison.toHom_ofHom, fixedPrimitiveRawComparison_toHom,
    PrimitiveComparison.toHom_ofHom]

/-- The source theory comparison is the whole identity, before and after raw classification. -/
theorem fixedPrimitiveRawComparison_sourceTheory {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) : (fixedPrimitiveRawComparison c).val.1 = Iso.refl S := rfl

/-- The independently retained target theory comparison is likewise the whole identity. -/
theorem fixedPrimitiveRawComparison_targetTheory {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) : (fixedPrimitiveRawComparison c).val.2.1 = Iso.refl T := rfl

/-- The whole source state comparison retains the original comparison and its actual inverse unit. -/
theorem fixedPrimitiveRawComparison_sourceState {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    (fixedPrimitiveRawComparison c).val.2.2.1 =
      c.sourceIso ≪≫ primitiveIdentityStateIso S Y.source := rfl

/-- The whole target state comparison independently retains the original comparison and inverse unit. -/
theorem fixedPrimitiveRawComparison_targetState {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    (fixedPrimitiveRawComparison c).val.2.2.2 =
      c.targetIso ≪≫ primitiveIdentityStateIso T Y.target := rfl

/-- Removing the inverse unit reads back the whole original source isomorphism. -/
theorem fixedPrimitiveRawComparison_source_recovery {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    (fixedPrimitiveRawComparison c).val.2.2.1 ≪≫
      (primitiveIdentityStateIso S Y.source).symm = c.sourceIso := by
  rw [fixedPrimitiveRawComparison_sourceState, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Removing the independently retained inverse unit reads back the whole original target isomorphism. -/
theorem fixedPrimitiveRawComparison_target_recovery {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    (fixedPrimitiveRawComparison c).val.2.2.2 ≪≫
      (primitiveIdentityStateIso T Y.target).symm = c.targetIso := by
  rw [fixedPrimitiveRawComparison_targetState, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- Source composition in the actual total square retains every original source carrier value. -/
theorem fixedPrimitiveRawComparison_source_square_apply {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) (s : S.signature.SortType) (x : X.source.obj.carrier s) :
    (TotalModel.state ((fixedPrimitiveArrowIso c).hom.left ≫
      (fixedPrimitiveObject Y).comparison)).hom.onSort s x =
      Y.comparison.onSort s (c.sourceIso.hom.hom.onSort s x) :=
  primitiveTotal_inclusion_comp_apply c.sourceIso.hom Y.comparison s x

end SHIGURE.SemanticChanges
