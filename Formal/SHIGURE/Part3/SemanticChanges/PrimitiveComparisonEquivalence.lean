import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveComparisonGroupoid
import Mathlib.CategoryTheory.Equivalence

/-! # Primitive changes and the full actual comma core

Construction 7.5 and Theorem 7.6, at an arbitrary fixed actual interpretation.
The inverse reads every comma object and every comma isomorphism into the raw
primitive presentation. The unit and counit retain both endpoint identities.

## Implementation notes

The forward functor is mathlib's induced functor. Its inverse is constructed
from `PrimitiveModelMap.ofModelHom` and the raw pointwise comparison square;
no choice of essential preimages or equivalence certificate is used. Object
recovery is equality, while arrow recovery is expressed through the explicit
unit and counit so that its endpoints are well typed.
-/

universe u

namespace SHIGURE.SemanticChanges

open CategoryTheory

variable {S T : Theory.{u}} {u : Interpretation S T}

/-- Read the actual endpoints and carrier functions of any comma object. -/
noncomputable def PrimitiveChange.ofComma
    (X : Comma (𝟭 (Model S)) u.pullback) : PrimitiveChange u :=
  ⟨X.left, X.right, PrimitiveModelMap.ofModelHom X.hom⟩

/-- The inverse object construction recovers the complete primitive change. -/
@[simp] theorem PrimitiveChange.ofComma_toComma (X : PrimitiveChange u) :
    ofComma X.toComma = X := by
  cases X with
  | mk A B h =>
    change PrimitiveChange.mk A B (PrimitiveModelMap.ofModelHom h.toModelHom) = _
    rw [PrimitiveModelMap.ofModelHom_toModelHom]

/-- The forward object construction recovers every actual comma object. -/
@[simp] theorem PrimitiveChange.toComma_ofComma
    (X : Comma (𝟭 (Model S)) u.pullback) : (ofComma X).toComma = X := by
  cases X with
  | mk A B h =>
    change Comma.mk A B (PrimitiveModelMap.ofModelHom h).toModelHom = _
    rw [PrimitiveModelMap.toModelHom_ofModelHom]

/-- Read any actual comma isomorphism as endpoint isomorphisms and the raw square. -/
noncomputable def PrimitiveComparison.ofActualCommaIso
    {X Y : Comma (𝟭 (Model S)) u.pullback} (f : X ≅ Y) :
    PrimitiveComparison (PrimitiveChange.ofComma X) (PrimitiveChange.ofComma Y) where
  sourceIso := Comma.leftIso f
  targetIso := Comma.rightIso f
  comm := (PrimitiveComparison.comm_iff _ _).2 (by
    change f.hom.left ≫ (PrimitiveModelMap.ofModelHom Y.hom).toModelHom =
      (PrimitiveModelMap.ofModelHom X.hom).toModelHom ≫ u.pullback.map f.hom.right
    simpa only [PrimitiveModelMap.toModelHom_ofModelHom] using f.hom.w)

/-- Evaluate all primitive changes and all raw comparison arrows in the comma core. -/
noncomputable def primitiveComparisonFunctor (u : Interpretation S T) :
    PrimitiveComparisonGroupoid u ⥤ Core (Comma (𝟭 (Model S)) u.pullback) :=
  inducedFunctor (PrimitiveChange.toCore (u := u))

/-- The explicit inverse reads actual objects and actual isomorphisms into raw data. -/
noncomputable def primitiveComparisonInverse (u : Interpretation S T) :
    Core (Comma (𝟭 (Model S)) u.pullback) ⥤ PrimitiveComparisonGroupoid u where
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
    (X : Core (Comma (𝟭 (Model S)) u.pullback)) :
    ((primitiveComparisonInverse u).obj X).source = X.of.left := rfl

/-- The inverse functor reads the actual target endpoint without modification. -/
@[simp] theorem primitiveComparisonInverse_obj_target
    (X : Core (Comma (𝟭 (Model S)) u.pullback)) :
    ((primitiveComparisonInverse u).obj X).target = X.of.right := rfl

/-- The inverse comparison reads the source endpoint isomorphism exactly. -/
@[simp] theorem primitiveComparisonInverse_map_source
    {X Y : Core (Comma (𝟭 (Model S)) u.pullback)} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom ((primitiveComparisonInverse u).map f)).sourceIso =
      Comma.leftIso f.iso := by
  change (PrimitiveComparison.ofHom
    (PrimitiveComparison.ofActualCommaIso f.iso).toHom).sourceIso = _
  rw [PrimitiveComparison.ofHom_toHom]
  rfl

/-- The inverse comparison reads the target endpoint isomorphism exactly. -/
@[simp] theorem primitiveComparisonInverse_map_target
    {X Y : Core (Comma (𝟭 (Model S)) u.pullback)} (f : X ⟶ Y) :
    (PrimitiveComparison.ofHom ((primitiveComparisonInverse u).map f)).targetIso =
      Comma.rightIso f.iso := by
  change (PrimitiveComparison.ofHom
    (PrimitiveComparison.ofActualCommaIso f.iso).toHom).targetIso = _
  rw [PrimitiveComparison.ofHom_toHom]
  rfl

/-- The unit component is the raw comparison with both endpoint identities. -/
noncomputable def primitiveComparisonUnitComponent (X : PrimitiveComparisonGroupoid u) :
    X ≅ (primitiveComparisonInverse u).obj ((primitiveComparisonFunctor u).obj X) :=
  InducedCategory.isoMk (Core.isoMk
    (PrimitiveComparison.toCommaIso {
      sourceIso := Iso.refl _
      targetIso := Iso.refl _
      comm := fun _ _ => rfl }))

/-- The counit component recovers the actual comma object with both endpoint identities. -/
noncomputable def primitiveComparisonCounitComponent
    (X : Core (Comma (𝟭 (Model S)) u.pullback)) :
    (primitiveComparisonFunctor u).obj ((primitiveComparisonInverse u).obj X) ≅ X :=
  Core.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    change (𝟙 _) ≫ X.of.hom = (PrimitiveModelMap.ofModelHom X.of.hom).toModelHom ≫
      u.pullback.map (𝟙 _)
    simp only [Category.id_comp, Functor.map_id, Category.comp_id,
      PrimitiveModelMap.toModelHom_ofModelHom]))

/-- Theorem 7.6 Set unit. Naturality of the reconstruction components makes simultaneous endpoint
recovery compatible with every raw comparison. -/
noncomputable def primitiveComparisonUnitIso :
    𝟭 (PrimitiveComparisonGroupoid u) ≅
      primitiveComparisonFunctor u ⋙ primitiveComparisonInverse u :=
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
    primitiveComparisonInverse u ⋙ primitiveComparisonFunctor u ≅
      𝟭 (Core (Comma (𝟭 (Model S)) u.pullback)) :=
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
noncomputable def primitiveComparisonEquivalence (u : Interpretation S T) :
    PrimitiveComparisonGroupoid u ≌ Core (Comma (𝟭 (Model S)) u.pullback) where
  functor := primitiveComparisonFunctor u
  inverse := primitiveComparisonInverse u
  unitIso := primitiveComparisonUnitIso
  counitIso := primitiveComparisonCounitIso
  functor_unitIso_comp X := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> change (𝟙 _) ≫ 𝟙 _ = 𝟙 _ <;> exact Category.id_comp _

/-- Every raw object is recovered by the specified inverse, as an equality. -/
@[simp] theorem primitiveComparisonEquivalence_inverse_obj_functor_obj
    (X : PrimitiveComparisonGroupoid u) :
    (primitiveComparisonEquivalence u).inverse.obj
      ((primitiveComparisonEquivalence u).functor.obj X) = X :=
  PrimitiveChange.ofComma_toComma X

/-- Every actual comma-core object is recovered, as an equality. -/
@[simp] theorem primitiveComparisonEquivalence_functor_obj_inverse_obj
    (X : Core (Comma (𝟭 (Model S)) u.pullback)) :
    (primitiveComparisonEquivalence u).functor.obj
      ((primitiveComparisonEquivalence u).inverse.obj X) = X := by
  cases X with
  | mk X => exact congrArg Core.mk (PrimitiveChange.toComma_ofComma X)

/-- Every raw groupoid arrow is recovered through the explicit unit components. -/
theorem primitiveComparisonHom_roundtrip {X Y : PrimitiveComparisonGroupoid u} (f : X ⟶ Y) :
    (primitiveComparisonUnitComponent X).hom ≫
      (primitiveComparisonInverse u).map ((primitiveComparisonFunctor u).map f) ≫
      (primitiveComparisonUnitComponent Y).inv = f := by
  apply InducedCategory.hom_ext
  apply Core.hom_ext
  apply Comma.hom_ext
  · change (𝟙 _) ≫ f.hom.iso.hom.left ≫ 𝟙 _ = f.hom.iso.hom.left
    simp only [Category.id_comp, Category.comp_id]
  · change (𝟙 _) ≫ f.hom.iso.hom.right ≫ 𝟙 _ = f.hom.iso.hom.right
    simp only [Category.id_comp, Category.comp_id]

/-- Recover the entire raw endpoint comparison, including its pointwise square. -/
theorem primitiveComparison_roundtrip {X Y : PrimitiveComparisonGroupoid u}
    (f : PrimitiveComparison X Y) :
    PrimitiveComparison.ofHom ((primitiveComparisonUnitComponent X).hom ≫
      (primitiveComparisonInverse u).map ((primitiveComparisonFunctor u).map f.toHom) ≫
      (primitiveComparisonUnitComponent Y).inv) = f := by
  rw [primitiveComparisonHom_roundtrip, PrimitiveComparison.ofHom_toHom]

/-- Every actual comma-core arrow is recovered through the explicit counit components. -/
theorem primitiveComparisonCommaHom_roundtrip
    {X Y : Core (Comma (𝟭 (Model S)) u.pullback)} (f : X ⟶ Y) :
    (primitiveComparisonCounitComponent X).inv ≫
      (primitiveComparisonFunctor u).map ((primitiveComparisonInverse u).map f) ≫
      (primitiveComparisonCounitComponent Y).hom = f := by
  apply Core.hom_ext
  apply Comma.hom_ext
  · change (𝟙 _) ≫ f.iso.hom.left ≫ 𝟙 _ = f.iso.hom.left
    simp only [Category.id_comp, Category.comp_id]
  · change (𝟙 _) ≫ f.iso.hom.right ≫ 𝟙 _ = f.iso.hom.right
    simp only [Category.id_comp, Category.comp_id]

end SHIGURE.SemanticChanges
