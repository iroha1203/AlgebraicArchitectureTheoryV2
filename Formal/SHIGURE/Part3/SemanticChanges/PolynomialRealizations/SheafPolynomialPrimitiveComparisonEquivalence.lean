import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPrimitiveComparisons
import Mathlib.CategoryTheory.Equivalence

/-! # Recovery of all original fixed-interpretation sheaf changes and comparisons -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange

open AlgebraicGeometry CategoryTheory

variable {X : Scheme.{u}} {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {i : Interpretation S T}

/-- Read both independent endpoints and every original carrier map of an actual comma object. -/
def ofComma (M : InterpretationComma X i) : PrimitiveSheafChange X i :=
  ⟨M.left, M.right, PrimitiveStateMap.ofHom M.hom⟩

/-- The raw object round trip normalizes to the supplied primitive sheaf change. -/
@[simp] theorem ofComma_toComma (M : PrimitiveSheafChange X i) : ofComma M.toComma = M := by
  cases M with
  | mk A B h =>
    change PrimitiveSheafChange.mk A B (PrimitiveStateMap.ofHom h.toHom) = _
    rw [PrimitiveStateMap.ofHom_toHom]

/-- The native object round trip normalizes to the original comma object. -/
@[simp] theorem toComma_ofComma (M : InterpretationComma X i) : (ofComma M).toComma = M := by
  cases M with
  | mk A B h =>
    change (⟨A, B, (PrimitiveStateMap.ofHom h).toHom⟩ : InterpretationComma X i) = _
    rw [PrimitiveStateMap.toHom_ofHom]

/-- Read the original two independent endpoint isomorphisms and the full carrier square. -/
def ofActualCommaIso {M N : InterpretationComma X i} (f : M ≅ N) :
    Comparison (ofComma M) (ofComma N) where
  sourceIso := Comma.leftIso f
  targetIso := Comma.rightIso f
  comm := (Comparison.comm_iff _ _).2 (by
    change f.hom.left ≫ (PrimitiveStateMap.ofHom N.hom).toHom =
      (PrimitiveStateMap.ofHom M.hom).toHom ≫ (interpretationPullbackFunctor i).map f.hom.right
    simpa only [PrimitiveStateMap.toHom_ofHom] using f.hom.w)

/-- The literal primitive presentation sends each raw square to its actual comma isomorphism. -/
def comparisonFunctor (X : Scheme.{u}) (i : Interpretation S T) :
    PrimitiveSheafChange X i ⥤ Core (InterpretationComma X i) where
  obj M := ⟨M.toComma⟩
  map f := ⟨f.toCommaIso⟩
  map_id _ := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> rfl
  map_comp _ _ := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> rfl

/-- The inverse constructs raw data from any original object and comparison. -/
def comparisonInverse (X : Scheme.{u}) (i : Interpretation S T) :
    Core (InterpretationComma X i) ⥤ PrimitiveSheafChange X i where
  obj M := ofComma M.of
  map f := ofActualCommaIso f.iso
  map_id _ := by
    apply Comparison.ext <;> apply Iso.ext <;> rfl
  map_comp _ _ := by
    apply Comparison.ext <;> apply Iso.ext <;> rfl

/-- The unit keeps both full original models by identity isomorphisms. -/
private def comparisonUnitComponent (M : PrimitiveSheafChange X i) :
    M ≅ (comparisonInverse X i).obj ((comparisonFunctor X i).obj M) :=
  (Groupoid.isoEquivHom _ _).symm {
    sourceIso := Iso.refl _
    targetIso := Iso.refl _
    comm := by
      intro s
      change (𝟙 _) ≫ M.state.toHom.onSort s = M.state.onSort s ≫ 𝟙 _
      rw [PrimitiveStateMap.toHom_onSort, Category.id_comp, Category.comp_id] }

/-- The counit is the actual original comparison with both endpoint identities. -/
private def comparisonCounitComponent (M : Core (InterpretationComma X i)) :
    (comparisonFunctor X i).obj ((comparisonInverse X i).obj M) ≅ M :=
  Core.isoMk (Comma.isoMk (Iso.refl _) (Iso.refl _) (by
    change (𝟙 _) ≫ M.of.hom = (PrimitiveStateMap.ofHom M.of.hom).toHom ≫
      (interpretationPullbackFunctor i).map (𝟙 _)
    rw [PrimitiveStateMap.toHom_ofHom, Category.id_comp]
    exact ((congrArg (fun k => M.of.hom ≫ k)
      ((interpretationPullbackFunctor (X := X) i).map_id M.of.right)).trans
      (Category.comp_id M.of.hom)).symm))

/-- The raw fixed-interpretation groupoid presents the entire original native comma core. -/
def comparisonEquivalence (X : Scheme.{u}) (i : Interpretation S T) :
    PrimitiveSheafChange X i ≌ Core (InterpretationComma X i) where
  functor := comparisonFunctor X i
  inverse := comparisonInverse X i
  unitIso := NatIso.ofComponents comparisonUnitComponent (by
    intro M N f
    apply Comparison.ext <;> apply Iso.ext
    · change f.sourceIso.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.sourceIso.hom
      simp only [Category.id_comp, Category.comp_id]
    · change f.targetIso.hom ≫ 𝟙 _ = 𝟙 _ ≫ f.targetIso.hom
      simp only [Category.id_comp, Category.comp_id])
  counitIso := NatIso.ofComponents comparisonCounitComponent (by
    intro M N f
    apply Core.hom_ext
    apply Comma.hom_ext
    · change f.iso.hom.left ≫ 𝟙 _ = 𝟙 _ ≫ f.iso.hom.left
      simp only [Category.id_comp, Category.comp_id]
    · change f.iso.hom.right ≫ 𝟙 _ = 𝟙 _ ≫ f.iso.hom.right
      simp only [Category.id_comp, Category.comp_id])
  functor_unitIso_comp _ := by
    apply Core.hom_ext
    apply Comma.hom_ext <;> change (𝟙 _) ≫ 𝟙 _ = 𝟙 _ <;> exact Category.id_comp _

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels.PrimitiveSheafChange
