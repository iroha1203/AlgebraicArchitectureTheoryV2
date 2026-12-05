import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveTotalFixedCarrierReadout

/-! # Whole original input readouts for the fixed-interpretation functor

Construction 7.5's independently chosen endpoint isomorphisms satisfy its
primitive carrier square exactly when the corresponding independent four
total components satisfy Theorem 7.6's two equations. Both endpoint functors
agree with the existing fixed-interpretation endpoint functor followed by
the actual model-fiber inclusions.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}} {i : Interpretation S T}

/-- Equality of whole total arrows preserves their original carrier values heterogeneously. -/
private theorem total_point_heq {X Y : TotalModel.{u}} {f g : X ⟶ Y} (same : f = g)
    (s : X.base.signature.SortType) (x : X.fiber.obj.carrier s) :
    HEq ((TotalModel.state f).hom.onSort s x) ((TotalModel.state g).hom.onSort s x) := by
  cases same
  rfl

/-- Independent endpoint input for the fixed interpretation, before either square is known. -/
def fixedPrimitiveEndpointData (X Y : PrimitiveComparisonGroupoid i)
    (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    SetTotalComparisonData (fixedPrimitiveObject X).sourceTotal
      (fixedPrimitiveObject X).targetTotal (fixedPrimitiveObject Y).sourceTotal
      (fixedPrimitiveObject Y).targetTotal :=
  ⟨Iso.refl S, Iso.refl T,
    a ≪≫ primitiveIdentityStateIso S Y.source,
    b ≪≫ primitiveIdentityStateIso T Y.target⟩

/-- The actual raw adapter uses exactly the independently specified four components. -/
theorem fixedPrimitiveData_eq_endpointData {X Y : PrimitiveComparisonGroupoid i}
    (c : PrimitiveComparison X Y) :
    fixedPrimitiveData c = fixedPrimitiveEndpointData X Y c.sourceIso c.targetIso := rfl

/-- Theorem 7.6's two raw equations are equivalent to the original primitive
carrier square for independently specified endpoint isomorphisms. -/
theorem fixedPrimitiveEndpointData_square_iff (X Y : PrimitiveComparisonGroupoid i)
    (a : X.source ≅ Y.source) (b : X.target ≅ Y.target) :
    (∃ q : (fixedPrimitiveEndpointData X Y a b).TheorySquare
        (fixedPrimitiveObject X).comparison (fixedPrimitiveObject Y).comparison,
      (fixedPrimitiveEndpointData X Y a b).StateSquare
        (fixedPrimitiveObject X).comparison (fixedPrimitiveObject Y).comparison q) ↔
    (∀ s x, Y.comparison.onSort s (a.hom.hom.onSort s x) =
      b.hom.hom.onSort (i.onSort s) (X.comparison.onSort s x)) := by
  rw [(fixedPrimitiveEndpointData X Y a b).square_iff]
  change ((TotalEndpointIso.toIso (F := setTheorySemantics)
      ⟨Iso.refl S, a ≪≫ primitiveIdentityStateIso S Y.source⟩).hom ≫
      Y.comparison.toTotalHom = X.comparison.toTotalHom ≫
      (TotalEndpointIso.toIso (F := setTheorySemantics)
        ⟨Iso.refl T, b ≪≫ primitiveIdentityStateIso T Y.target⟩).hom) ↔ _
  rw [primitiveIdentityEndpoint_toIso, primitiveIdentityEndpoint_toIso]
  constructor
  · intro h s x
    have hp := eq_of_heq (total_point_heq h s x)
    change (TotalModel.state
      ((HasFibers.ι (p := TotalModel.projection) S).map a.hom ≫
        Y.comparison.toTotalHom)).hom.onSort s x =
      (TotalModel.state (X.comparison.toTotalHom ≫
        (HasFibers.ι (p := TotalModel.projection) T).map b.hom)).hom.onSort s x at hp
    rw [primitiveTotal_inclusion_comp_apply, primitiveTotal_comp_inclusion_apply] at hp
    exact hp
  · intro h
    exact primitiveComparison_total_square (⟨a, b, h⟩ : PrimitiveComparison X Y)

/-- The inserted source theory is the whole original source theory. -/
theorem fixedPrimitiveObject_sourceTheory (X : PrimitiveComparisonGroupoid i) :
    (fixedPrimitiveObject X).sourceTheory = S := rfl

/-- The inserted target theory is the whole independently chosen target theory. -/
theorem fixedPrimitiveObject_targetTheory (X : PrimitiveComparisonGroupoid i) :
    (fixedPrimitiveObject X).targetTheory = T := rfl

/-- The inserted source model is exactly the original source model. -/
theorem fixedPrimitiveObject_sourceModel (X : PrimitiveComparisonGroupoid i) :
    (fixedPrimitiveObject X).sourceModel = X.source := rfl

/-- The inserted target model is exactly the original independent target model. -/
theorem fixedPrimitiveObject_targetModel (X : PrimitiveComparisonGroupoid i) :
    (fixedPrimitiveObject X).targetModel = X.target := rfl

/-- The whole original primitive quotient is retained by object insertion. -/
theorem fixedPrimitiveObject_primitive (X : PrimitiveComparisonGroupoid i) :
    (fixedPrimitiveObject X).primitive = PrimitiveChangeQuotient.mk i X.comparison := rfl

/-- Reading the mapped source comparison returns the existing fiber image of the original source iso. -/
theorem fixedPrimitiveFunctor_map_source {X Y : PrimitiveComparisonGroupoid i} (f : X ⟶ Y) :
    Comma.leftIso (((fixedPrimitiveFunctor i).map f).hom.iso) =
      (HasFibers.ι (p := TotalModel.projection) S).mapIso
        (PrimitiveComparison.ofHom f).sourceIso :=
  fixedPrimitiveArrowIso_source (PrimitiveComparison.ofHom f)

/-- Reading the mapped target independently returns the existing fiber image of the original target iso. -/
theorem fixedPrimitiveFunctor_map_target {X Y : PrimitiveComparisonGroupoid i} (f : X ⟶ Y) :
    Comma.rightIso (((fixedPrimitiveFunctor i).map f).hom.iso) =
      (HasFibers.ι (p := TotalModel.projection) T).mapIso
        (PrimitiveComparison.ofHom f).targetIso :=
  fixedPrimitiveArrowIso_target (PrimitiveComparison.ofHom f)

/-- Source evaluation commutes with the fixed-interpretation endpoint functor and fiber inclusion. -/
theorem fixedPrimitiveFunctor_source (i : Interpretation S T) :
    fixedPrimitiveFunctor i ⋙ primitiveTotalComparisonFunctor ⋙ source TotalModel =
      primitiveEndpoints i ⋙ CategoryTheory.Prod.fst (Core (Model S)) (Core (Model T)) ⋙
        (HasFibers.ι (p := TotalModel.projection) S).core := by
  rfl

/-- Target evaluation independently commutes with its original endpoint functor and fiber inclusion. -/
theorem fixedPrimitiveFunctor_target (i : Interpretation S T) :
    fixedPrimitiveFunctor i ⋙ primitiveTotalComparisonFunctor ⋙ target TotalModel =
      primitiveEndpoints i ⋙ CategoryTheory.Prod.snd (Core (Model S)) (Core (Model T)) ⋙
        (HasFibers.ι (p := TotalModel.projection) T).core := by
  rfl


end SHIGURE.SemanticChanges
