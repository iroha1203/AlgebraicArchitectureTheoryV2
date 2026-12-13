import Formal.SHIGURE.Part3.SemanticChanges.CopyingPrimitiveComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.CategoricalPullback
import Mathlib.CategoryTheory.Equivalence

/-! # Primitive changes and the full actual comma core

Construction 7.5 and Theorem 7.6, at an arbitrary fixed actual interpretation.
The inverse reads every comma object and every comma isomorphism into the raw
primitive presentation. The unit and counit retain both endpoint identities.

## Implementation notes

The forward functor is mathlib's induced functor. Its inverse is constructed
from `PrimitiveModelMap.ofModelHom` and the raw carrier sheaf comparison square;
no choice of essential preimages or equivalence certificate is used. Object
recovery is equality, while arrow recovery is expressed through the explicit
unit and counit so that its endpoints are well typed. The specified-endpoint
two-fiber then retains both supplied endpoint identifications and recovers the
discrete full native model Hom set, with sectionwise carrier readout.
-/

universe u

namespace SHIGURE.SemanticChanges.CopyingTheory

open AlgebraicGeometry CategoryTheory

variable {S T : Theory.{u}} {B₀ : Scheme.{u}} {i : Interpretation S T}

/-- Read the actual endpoints and carrier sheaf morphisms of any comma object. -/
noncomputable def PrimitiveChange.ofComma
    (X : Comma (𝟭 (Models S B₀)) (pullback i B₀)) : PrimitiveChange (B₀ := B₀) i :=
  ⟨X.left, X.right, PrimitiveModelMap.ofModelHom X.hom⟩

/-- The inverse object construction recovers the complete primitive change. -/
@[simp] theorem PrimitiveChange.ofComma_toComma (X : PrimitiveChange (B₀ := B₀) i) :
    ofComma X.toComma = X := by
  cases X with
  | mk A B h =>
    change PrimitiveChange.mk A B (PrimitiveModelMap.ofModelHom h.toModelHom) = _
    rw [PrimitiveModelMap.ofModelHom_toModelHom]

/-- The forward object construction recovers every actual comma object. -/
@[simp] theorem PrimitiveChange.toComma_ofComma
    (X : Comma (𝟭 (Models S B₀)) (pullback i B₀)) : (ofComma X).toComma = X := by
  cases X with
  | mk A B h =>
    change Comma.mk A B (PrimitiveModelMap.ofModelHom h).toModelHom = _
    rw [PrimitiveModelMap.toModelHom_ofModelHom]

/-- Read any actual comma isomorphism as endpoint isomorphisms and the raw square. -/
noncomputable def PrimitiveComparison.ofActualCommaIso
    {X Y : Comma (𝟭 (Models S B₀)) (pullback i B₀)} (f : X ≅ Y) :
    PrimitiveComparison (PrimitiveChange.ofComma X) (PrimitiveChange.ofComma Y) where
  sourceIso := Comma.leftIso f
  targetIso := Comma.rightIso f
  comm := (PrimitiveComparison.comm_iff _ _).2 (by
    change f.hom.left ≫ (PrimitiveModelMap.ofModelHom Y.hom).toModelHom =
      (PrimitiveModelMap.ofModelHom X.hom).toModelHom ≫ (pullback i B₀).map f.hom.right
    simpa only [PrimitiveModelMap.toModelHom_ofModelHom] using f.hom.w)

/-- Evaluate all primitive changes and all raw comparison arrows in the comma core. -/
noncomputable def primitiveComparisonFunctor (i : Interpretation S T) (B₀ : Scheme.{u}) :
    PrimitiveComparisonGroupoid i B₀ ⥤ Core (Comma (𝟭 (Models S B₀)) (pullback i B₀)) :=
  inducedFunctor (PrimitiveChange.toCore (i := i))

/-- The explicit inverse reads actual objects and actual isomorphisms into raw data. -/
noncomputable def primitiveComparisonInverse (i : Interpretation S T) (B₀ : Scheme.{u}) :
    Core (Comma (𝟭 (Models S B₀)) (pullback i B₀)) ⥤ PrimitiveComparisonGroupoid i B₀ where
  obj X := PrimitiveChange.ofComma X.of
  map f := (PrimitiveComparison.ofActualCommaIso f.iso).toHom
  map_id X := by
    apply InducedCategory.hom_ext
    apply Core.hom_ext
    apply Comma.hom_ext <;> rfl
  map_comp f g := by
    apply InducedCategory.hom_ext
    apply Core.hom_ext
    apply Comma.hom_ext <;> rfl

/-- The inverse functor reads the actual source endpoint without modification. -/
@[simp] theorem primitiveComparisonInverse_obj_source
    (X : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))) :
    ((primitiveComparisonInverse i B₀).obj X).source = X.of.left := rfl

/-- The inverse functor reads the actual target endpoint without modification. -/
@[simp] theorem primitiveComparisonInverse_obj_target
    (X : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))) :
    ((primitiveComparisonInverse i B₀).obj X).target = X.of.right := rfl

/-- The inverse comparison reads the source endpoint isomorphism exactly. -/
@[simp] theorem primitiveComparisonInverse_map_source
    {X Y : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom ((primitiveComparisonInverse i B₀).map f)).sourceIso =
      Comma.leftIso f.iso := by
  change (PrimitiveComparison.ofHom
    (PrimitiveComparison.ofActualCommaIso f.iso).toHom).sourceIso = _
  rw [PrimitiveComparison.ofHom_toHom]
  rfl

/-- The inverse comparison reads the target endpoint isomorphism exactly. -/
@[simp] theorem primitiveComparisonInverse_map_target
    {X Y : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom ((primitiveComparisonInverse i B₀).map f)).targetIso =
      Comma.rightIso f.iso := by
  change (PrimitiveComparison.ofHom
    (PrimitiveComparison.ofActualCommaIso f.iso).toHom).targetIso = _
  rw [PrimitiveComparison.ofHom_toHom]
  rfl

/-- The unit component is the raw comparison with both endpoint identities. -/
noncomputable def primitiveComparisonUnitComponent (X : PrimitiveComparisonGroupoid i B₀) :
    X ≅ (primitiveComparisonInverse i B₀).obj ((primitiveComparisonFunctor i B₀).obj X) :=
  InducedCategory.isoMk (Core.isoMk
    (PrimitiveComparison.toCommaIso {
      sourceIso := Iso.refl _
      targetIso := Iso.refl _
      comm := fun s => by
        change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
        simp only [Category.id_comp, Category.comp_id]
        change X.comparison.val s = X.comparison.val s
        rfl }))

/-- The counit component recovers the actual comma object with both endpoint identities. -/
noncomputable def primitiveComparisonCounitComponent
    (X : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))) :
    (primitiveComparisonFunctor i B₀).obj ((primitiveComparisonInverse i B₀).obj X) ≅ X :=
  Core.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    change (𝟙 _) ≫ X.of.hom = (PrimitiveModelMap.ofModelHom X.of.hom).toModelHom ≫
      (pullback i B₀).map (𝟙 _)
    simp only [Category.id_comp, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id,
      PrimitiveModelMap.toModelHom_ofModelHom]))

/-- Theorem 7.6 copying unit. The endpoint components of each raw comparison make reconstruction
natural on the full primitive groupoid. -/
noncomputable def primitiveComparisonUnitIso :
    𝟭 (PrimitiveComparisonGroupoid i B₀) ≅
      primitiveComparisonFunctor i B₀ ⋙ primitiveComparisonInverse i B₀ :=
  NatIso.ofComponents primitiveComparisonUnitComponent (by
    intro X Y f
    apply InducedCategory.hom_ext
    apply Core.hom_ext
    apply Comma.hom_ext
    · change f.hom.iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.iso.hom.left
      simp only [Category.id_comp, Category.comp_id]
    · change f.hom.iso.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.iso.hom.right
      simp only [Category.id_comp, Category.comp_id])

/-- Naturality of the actual comma object recovery components. -/
noncomputable def primitiveComparisonCounitIso :
    primitiveComparisonInverse i B₀ ⋙ primitiveComparisonFunctor i B₀ ≅
      𝟭 (Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))) :=
  NatIso.ofComponents primitiveComparisonCounitComponent (by
    intro X Y f
    apply Core.hom_ext
    apply Comma.hom_ext
    · change f.iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.iso.hom.left
      simp only [Category.id_comp, Category.comp_id]
    · change f.iso.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ f.iso.hom.right
      simp only [Category.id_comp, Category.comp_id])

/-- Theorem 7.6 at the comparison-groupoid level: all primitive changes and
all endpoint comparison squares present the full actual comma core. -/
noncomputable def primitiveComparisonEquivalence (i : Interpretation S T) (B₀ : Scheme.{u}) :
    PrimitiveComparisonGroupoid i B₀ ≌ Core (Comma (𝟭 (Models S B₀)) (pullback i B₀)) where
  functor := primitiveComparisonFunctor i B₀
  inverse := primitiveComparisonInverse i B₀
  unitIso := primitiveComparisonUnitIso
  counitIso := primitiveComparisonCounitIso
  functor_unitIso_comp X := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> change (𝟙 _) ≫ 𝟙 _ = 𝟙 _ <;> exact Category.id_comp _

/-- Every raw object is recovered by the specified inverse, as an equality. -/
@[simp] theorem primitiveComparisonEquivalence_inverse_obj_functor_obj
    (X : PrimitiveComparisonGroupoid i B₀) :
    (primitiveComparisonEquivalence i B₀).inverse.obj
      ((primitiveComparisonEquivalence i B₀).functor.obj X) = X :=
  PrimitiveChange.ofComma_toComma X

/-- Every actual comma-core object is recovered, as an equality. -/
@[simp] theorem primitiveComparisonEquivalence_functor_obj_inverse_obj
    (X : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))) :
    (primitiveComparisonEquivalence i B₀).functor.obj
      ((primitiveComparisonEquivalence i B₀).inverse.obj X) = X := by
  cases X with
  | mk X => exact congrArg Core.mk (PrimitiveChange.toComma_ofComma X)

/-- Every raw groupoid arrow is recovered through the explicit unit components. -/
theorem primitiveComparisonHom_roundtrip {X Y : PrimitiveComparisonGroupoid i B₀} (f : X ⟶ Y) :
    (primitiveComparisonUnitComponent X).hom ≫
      (primitiveComparisonInverse i B₀).map ((primitiveComparisonFunctor i B₀).map f) ≫
      (primitiveComparisonUnitComponent Y).inv = f := by
  apply InducedCategory.hom_ext
  apply Core.hom_ext
  apply Comma.hom_ext
  · change (𝟙 _) ≫ f.hom.iso.hom.left ≫ 𝟙 _ = f.hom.iso.hom.left
    simp only [Category.id_comp, Category.comp_id]
  · change (𝟙 _) ≫ f.hom.iso.hom.right ≫ 𝟙 _ = f.hom.iso.hom.right
    simp only [Category.id_comp, Category.comp_id]

/-- Recover the entire raw endpoint comparison, including its pointwise square. -/
theorem primitiveComparison_roundtrip {X Y : PrimitiveComparisonGroupoid i B₀}
    (f : PrimitiveComparison X Y) :
    PrimitiveComparison.ofHom ((primitiveComparisonUnitComponent X).hom ≫
      (primitiveComparisonInverse i B₀).map ((primitiveComparisonFunctor i B₀).map f.toHom) ≫
      (primitiveComparisonUnitComponent Y).inv) = f := by
  rw [primitiveComparisonHom_roundtrip, PrimitiveComparison.ofHom_toHom]

/-- Every actual comma-core arrow is recovered through the explicit counit components. -/
theorem primitiveComparisonCommaHom_roundtrip
    {X Y : Core (Comma (𝟭 (Models S B₀)) (pullback i B₀))} (f : X ⟶ Y) :
    (primitiveComparisonCounitComponent X).inv ≫
      (primitiveComparisonFunctor i B₀).map ((primitiveComparisonInverse i B₀).map f) ≫
      (primitiveComparisonCounitComponent Y).hom = f := by
  apply Core.hom_ext
  apply Comma.hom_ext
  · change (𝟙 _) ≫ f.iso.hom.left ≫ 𝟙 _ = f.iso.hom.left
    simp only [Category.id_comp, Category.comp_id]
  · change (𝟙 _) ≫ f.iso.hom.right ≫ 𝟙 _ = f.iso.hom.right
    simp only [Category.id_comp, Category.comp_id]

open AlgebraicGeometry CategoryTheory SHIGURE.ConstrainedChanges

variable {S T : Theory.{u}} {B₀ : Scheme.{u}}

/-- The specified-endpoint two-fiber of all primitive changes and comparisons. -/
abbrev PrimitiveEndpointFiber (i : Interpretation S T) (A : Models S B₀) (B : Models T B₀) :=
  EndpointFiber (primitiveEndpoints i B₀) (Core.mk A, Core.mk B)

variable {i : Interpretation S T} {A : Models S B₀} {B : Models T B₀}

/-- Read the supplied source identification from the actual two-fiber. -/
def primitiveSourceIdentification (D : PrimitiveEndpointFiber i A B) : D.fst.source ≅ A :=
  D.iso.hom.1.iso

/-- Read the supplied target identification from the actual two-fiber. -/
def primitiveTargetIdentification (D : PrimitiveEndpointFiber i A B) : D.fst.target ≅ B :=
  D.iso.hom.2.iso

/-- Transport the original model arrow using both specified identifications. -/
noncomputable def strictPrimitiveHom (D : PrimitiveEndpointFiber i A B) :
    A ⟶ (pullback i B₀).obj B :=
  (primitiveSourceIdentification D).inv ≫ D.fst.comparison.toModelHom ≫
    (pullback i B₀).map (primitiveTargetIdentification D).hom

/-- The strictified arrow retains the original sheaf morphism at every sort. -/
theorem strictPrimitiveHom_onSort (D : PrimitiveEndpointFiber i A B)
    (s : S.signature.SortType) :
    (strictPrimitiveHom D).hom.onSort s =
      (primitiveSourceIdentification D).inv.hom.onSort s ≫ D.fst.comparison.val s ≫
        (primitiveTargetIdentification D).hom.hom.onSort (i.onSort s) := rfl

/-- The strictified arrow reads the original sheaf maps on every section. -/
theorem strictPrimitiveHom_apply (D : PrimitiveEndpointFiber i A B)
    (s : S.signature.SortType) (U : (Over B₀)ᵒᵖ) (x : (A.obj.carrier s).val.obj U) :
    ((strictPrimitiveHom D).hom.onSort s).val.app U x =
      ((primitiveTargetIdentification D).hom.hom.onSort (i.onSort s)).val.app U
        ((D.fst.comparison.val s).val.app U
          (((primitiveSourceIdentification D).inv.hom.onSort s).val.app U x)) := rfl

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges

variable {S T : Theory.{u}} {B₀ : Scheme.{u}} {i : Interpretation S T} {A : Models S B₀} {B : Models T B₀}

/-- Transport a square by both specified endpoint isomorphisms. -/
private theorem transported_square_iff
    {C D : Type*} [Category C] [Category D] (F : D ⥤ C)
    {x y a : C} {x' y' b : D} (α : x ≅ a) (β : y ≅ a)
    (α' : x' ≅ b) (β' : y' ≅ b) (h : x ⟶ F.obj x') (k : y ⟶ F.obj y') :
    α.inv ≫ h ≫ F.map α'.hom = β.inv ≫ k ≫ F.map β'.hom ↔
      (α ≪≫ β.symm).hom ≫ k = h ≫ F.map (α' ≪≫ β'.symm).hom := by
  constructor
  · intro same
    have transported := congrArg (fun q => α.hom ≫ q ≫ F.map β'.inv) same
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id] using transported.symm
  · intro square
    simp only [Iso.trans_hom, Iso.symm_hom] at square
    rw [F.map_comp] at square
    have transported := congrArg (fun q => α.inv ≫ q ≫ F.map β'.hom) square
    simpa only [Category.assoc,
      Iso.inv_hom_id_assoc, ← F.map_comp, Iso.inv_hom_id,
      F.map_id, Category.comp_id] using transported.symm

/-- A fiber arrow's entire source isomorphism is forced by the specified source identifications. -/
theorem primitiveFiberHom_source {X Y : PrimitiveEndpointFiber i A B} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom f.fst).sourceIso =
      primitiveSourceIdentification X ≪≫ (primitiveSourceIdentification Y).symm := by
  have h := congrArg (fun q => q.1.iso.hom)
    (endpointFiber_hom_condition (primitiveEndpoints i B₀) (Core.mk A, Core.mk B) f)
  apply Iso.ext
  apply (cancel_mono (primitiveSourceIdentification Y).hom).1
  change (Comma.leftIso f.fst.hom.iso).hom ≫ (primitiveSourceIdentification Y).hom = _
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using h

/-- A fiber arrow's entire target isomorphism is forced by the specified target identifications. -/
theorem primitiveFiberHom_target {X Y : PrimitiveEndpointFiber i A B} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom f.fst).targetIso =
      primitiveTargetIdentification X ≪≫ (primitiveTargetIdentification Y).symm := by
  have h := congrArg (fun q => q.2.iso.hom)
    (endpointFiber_hom_condition (primitiveEndpoints i B₀) (Core.mk A, Core.mk B) f)
  apply Iso.ext
  apply (cancel_mono (primitiveTargetIdentification Y).hom).1
  change (Comma.rightIso f.fst.hom.iso).hom ≫ (primitiveTargetIdentification Y).hom = _
  simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] using h

/-- Every actual fiber comparison preserves the strict model arrow. -/
theorem strictPrimitiveHom_invariant {X Y : PrimitiveEndpointFiber i A B} (f : X ⟶ Y) :
    strictPrimitiveHom X = strictPrimitiveHom Y := by
  apply (transported_square_iff (pullback i B₀)
    (primitiveSourceIdentification X) (primitiveSourceIdentification Y)
    (primitiveTargetIdentification X) (primitiveTargetIdentification Y)
    X.fst.comparison.toModelHom Y.fst.comparison.toModelHom).2
  have square := (PrimitiveComparison.comm_iff _ _).1
    (PrimitiveComparison.ofHom f.fst).comm
  rw [primitiveFiberHom_source f, primitiveFiberHom_target f] at square
  exact square

/-- Equality of the readout reconstructs the raw comparison with exactly the forced endpoint data. -/
noncomputable def primitiveComparisonOfStrictEq
    {X Y : PrimitiveEndpointFiber i A B} (same : strictPrimitiveHom X = strictPrimitiveHom Y) :
    PrimitiveComparison X.fst Y.fst where
  sourceIso := primitiveSourceIdentification X ≪≫ (primitiveSourceIdentification Y).symm
  targetIso := primitiveTargetIdentification X ≪≫ (primitiveTargetIdentification Y).symm
  comm := (PrimitiveComparison.comm_iff _ _).2
    ((transported_square_iff (pullback i B₀)
      (primitiveSourceIdentification X) (primitiveSourceIdentification Y)
      (primitiveTargetIdentification X) (primitiveTargetIdentification Y)
      X.fst.comparison.toModelHom Y.fst.comparison.toModelHom).1 same)

/-- The reconstructed raw square is a morphism of the actual specified-endpoint fiber. -/
noncomputable def primitiveFiberHomOfStrictEq
    {X Y : PrimitiveEndpointFiber i A B} (same : strictPrimitiveHom X = strictPrimitiveHom Y) :
    X ⟶ Y :=
  endpointFiberHom (primitiveEndpoints i B₀) (Core.mk A, Core.mk B)
    (primitiveComparisonOfStrictEq same).toHom (by
      apply Prod.ext
      · apply Core.hom_ext
        change ((primitiveSourceIdentification X) ≪≫
          (primitiveSourceIdentification Y).symm).hom ≫
          (primitiveSourceIdentification Y).hom = (primitiveSourceIdentification X).hom
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id]
      · apply Core.hom_ext
        change ((primitiveTargetIdentification X) ≪≫
          (primitiveTargetIdentification Y).symm).hom ≫
          (primitiveTargetIdentification Y).hom = (primitiveTargetIdentification X).hom
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
          Iso.inv_hom_id, Category.comp_id])

/-- All fiber comparisons, including their complete raw square, are recovered uniquely. -/
theorem primitiveFiberHom_unique {X Y : PrimitiveEndpointFiber i A B} (f g : X ⟶ Y) :
    f = g := by
  apply CategoricalPullback.hom_ext
  · apply PrimitiveComparison.homEquiv.symm.injective
    apply PrimitiveComparison.ext
    · exact (primitiveFiberHom_source f).trans (primitiveFiberHom_source g).symm
    · exact (primitiveFiberHom_target f).trans (primitiveFiberHom_target g).symm
  · exact Subsingleton.elim _ _

/-- Reconstructing from the invariant of a given arrow returns that complete fiber arrow. -/
theorem primitiveFiberHom_recovery {X Y : PrimitiveEndpointFiber i A B} (f : X ⟶ Y) :
    primitiveFiberHomOfStrictEq (strictPrimitiveHom_invariant f) = f :=
  primitiveFiberHom_unique _ f

/-- Reading the reconstructed fiber arrow recovers the constructed raw endpoint square. -/
@[simp] theorem primitiveFiberHomOfStrictEq_comparison
    {X Y : PrimitiveEndpointFiber i A B} (same : strictPrimitiveHom X = strictPrimitiveHom Y) :
    PrimitiveComparison.ofHom (primitiveFiberHomOfStrictEq same).fst =
      primitiveComparisonOfStrictEq same :=
  PrimitiveComparison.ofHom_toHom _

/-- The actual Hom type is equivalent to equality of strict arrows. -/
noncomputable def primitiveFiberHomEquiv
    (X Y : PrimitiveEndpointFiber i A B) :
    (X ⟶ Y) ≃ (strictPrimitiveHom X = strictPrimitiveHom Y) where
  toFun := strictPrimitiveHom_invariant
  invFun := primitiveFiberHomOfStrictEq
  left_inv f := primitiveFiberHom_unique _ f
  right_inv _ := Subsingleton.elim _ _

/-- Insert an arbitrary strict model arrow, retaining identity endpoint identifications. -/
noncomputable def primitiveStrictObject (i : Interpretation S T) (A : Models S B₀) (B : Models T B₀)
    (h : A ⟶ (pullback i B₀).obj B) : PrimitiveEndpointFiber i A B :=
  endpointFiberObj (primitiveEndpoints i B₀) (Core.mk A, Core.mk B)
    ⟨A, B, PrimitiveModelMap.ofModelHom h⟩ (Iso.refl _)

/-- The strict inverse object reads back the complete supplied model arrow. -/
@[simp] theorem strictPrimitiveHom_strictObject (h : A ⟶ (pullback i B₀).obj B) :
    strictPrimitiveHom (primitiveStrictObject i A B h) = h := by
  change (𝟙 A) ≫ (PrimitiveModelMap.ofModelHom h).toModelHom ≫
    (pullback i B₀).map (𝟙 B) = h
  simp only [PrimitiveModelMap.toModelHom_ofModelHom, CategoryTheory.Functor.map_id,
    Category.id_comp, CategoryTheory.Category.comp_id]

/-- The forward functor reads the transported original primitive carrier maps. -/
noncomputable def primitiveEndpointReadout (i : Interpretation S T) (A : Models S B₀) (B : Models T B₀) :
    PrimitiveEndpointFiber i A B ⥤ Discrete (A ⟶ (pullback i B₀).obj B) where
  obj X := Discrete.mk (strictPrimitiveHom X)
  map f := Discrete.eqToHom (strictPrimitiveHom_invariant f)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The inverse functor inserts every strict model arrow as raw primitive sheaf maps. -/
noncomputable def primitiveEndpointStrictInverse
    (i : Interpretation S T) (A : Models S B₀) (B : Models T B₀) :
    Discrete (A ⟶ (pullback i B₀).obj B) ⥤ PrimitiveEndpointFiber i A B :=
  Discrete.functor (primitiveStrictObject i A B)

/-- The explicit unit comparison uses both specified endpoint identifications. -/
noncomputable def primitiveEndpointUnitIso
    (i : Interpretation S T) (A : Models S B₀) (B : Models T B₀) :
    𝟭 (PrimitiveEndpointFiber i A B) ≅
      primitiveEndpointReadout i A B ⋙ primitiveEndpointStrictInverse i A B :=
  NatIso.ofComponents (fun X =>
    asIso (primitiveFiberHomOfStrictEq
      (strictPrimitiveHom_strictObject (strictPrimitiveHom X)).symm))
    (fun _ => primitiveFiberHom_unique _ _)

/-- The explicit counit is the equality obtained by reading the inserted model arrow. -/
noncomputable def primitiveEndpointCounitIso
    (i : Interpretation S T) (A : Models S B₀) (B : Models T B₀) :
    primitiveEndpointStrictInverse i A B ⋙ primitiveEndpointReadout i A B ≅
      𝟭 (Discrete (A ⟶ (pullback i B₀).obj B)) :=
  Discrete.natIso (fun h => Discrete.eqToIso (strictPrimitiveHom_strictObject h.as))

/-- The specified-endpoint two-fiber is equivalent to the discrete full model Hom set. -/
noncomputable def primitiveEndpointFiberEquivalence
    (i : Interpretation S T) (A : Models S B₀) (B : Models T B₀) :
    PrimitiveEndpointFiber i A B ≌ Discrete (A ⟶ (pullback i B₀).obj B) where
  functor := primitiveEndpointReadout i A B
  inverse := primitiveEndpointStrictInverse i A B
  unitIso := primitiveEndpointUnitIso i A B
  counitIso := primitiveEndpointCounitIso i A B
  functor_unitIso_comp _ := Subsingleton.elim _ _

/-- The equivalence reads every section of the transported original carrier map. -/
theorem primitiveEndpointFiberEquivalence_apply (D : PrimitiveEndpointFiber i A B)
    (s : S.signature.SortType) (U : (Over B₀)ᵒᵖ) (x : (A.obj.carrier s).val.obj U) :
    (((primitiveEndpointFiberEquivalence i A B).functor.obj D).as.hom.onSort s).val.app U x =
      ((primitiveTargetIdentification D).hom.hom.onSort (i.onSort s)).val.app U
        ((D.fst.comparison.val s).val.app U
          (((primitiveSourceIdentification D).inv.hom.onSort s).val.app U x)) :=
  strictPrimitiveHom_apply D s U x

end SHIGURE.SemanticChanges.CopyingTheory
