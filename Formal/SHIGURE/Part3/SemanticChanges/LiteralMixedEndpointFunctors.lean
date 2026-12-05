import Formal.SHIGURE.Part3.SemanticChanges.LiteralMixedEndpointFixedMaps

/-! # Actual endpoint readback functors for all mixed fixed models

Construction 7.5 reads each independently interpreted original endpoint.
The complete original arrows, identities and compositions are retained in
the actual fixed-model categories of Definition 2.2.
-/

universe u

noncomputable section

namespace SHIGURE.SemanticChanges.LiteralMixed

open CategoryTheory

variable {K : Signature.{u}} {P Q : ClosedFixedTheory K}

/-- The whole actual source identity arrow is retained by fixed endpoint readback. -/
theorem readSourceMap_id (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    readSourceMap f D (𝟙 C) = 𝟙 (readSource f D C) := by
  apply FixedModel.Hom.ext
  simpa only [readSourceMap_modelHom, FixedModel.Hom.modelHom_id] using leftModelMap_id f C.model

/-- The whole actual independent target identity is retained by fixed endpoint readback. -/
theorem readTargetMap_id (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    readTargetMap f D (𝟙 C) = 𝟙 (readTarget f D C) := by
  apply FixedModel.Hom.ext
  simpa only [readTargetMap_modelHom, FixedModel.Hom.modelHom_id] using rightModelMap_id f C.model

/-- All original source fixed-arrow compositions are recovered in their original order. -/
theorem readSourceMap_comp (f : P ⟶ Q) (D : Structure K) {C C' C'' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') (h : FixedModel.Hom C' C'') :
    readSourceMap f D (g ≫ h) = readSourceMap f D g ≫ readSourceMap f D h := by
  apply FixedModel.Hom.ext
  simpa only [readSourceMap_modelHom, FixedModel.Hom.modelHom_comp] using
    leftModelMap_comp f g.modelHom h.modelHom

/-- All original target fixed-arrow compositions are independently recovered. -/
theorem readTargetMap_comp (f : P ⟶ Q) (D : Structure K) {C C' C'' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') (h : FixedModel.Hom C' C'') :
    readTargetMap f D (g ≫ h) = readTargetMap f D g ≫ readTargetMap f D h := by
  apply FixedModel.Hom.ext
  simpa only [readTargetMap_modelHom, FixedModel.Hom.modelHom_comp] using
    rightModelMap_comp f g.modelHom h.modelHom

/-- The actual whole source readback functor of Construction 7.5. -/
def readSourceFunctor (f : P ⟶ Q) (D : Structure K) : ComparisonFixedModel f D ⥤ P.fixedModels D where
  obj := readSource f D
  map := readSourceMap f D
  map_id := readSourceMap_id f D
  map_comp := readSourceMap_comp f D

/-- The actual independently interpreted target readback functor of Construction 7.5. -/
def readTargetFunctor (f : P ⟶ Q) (D : Structure K) : ComparisonFixedModel f D ⥤ Q.fixedModels D where
  obj := readTarget f D
  map := readTargetMap f D
  map_id := readTargetMap_id f D
  map_comp := readTargetMap_comp f D

/-- Source-functor object API retains the complete original read fixed model. -/
theorem readSourceFunctor_obj (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readSourceFunctor f D).obj C = readSource f D C := rfl

/-- Target-functor object API retains the complete independently read fixed model. -/
theorem readTargetFunctor_obj (f : P ⟶ Q) (D : Structure K) (C : ComparisonFixedModel f D) :
    (readTargetFunctor f D).obj C = readTarget f D C := rfl

/-- Source-functor arrow API retains the whole original fixed endpoint arrow. -/
theorem readSourceFunctor_map (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : (readSourceFunctor f D).map g = readSourceMap f D g := rfl

/-- Target-functor arrow API retains the whole independent fixed endpoint arrow. -/
theorem readTargetFunctor_map (f : P ⟶ Q) (D : Structure K) {C C' : ComparisonFixedModel f D}
    (g : FixedModel.Hom C C') : (readTargetFunctor f D).map g = readTargetMap f D g := rfl

end SHIGURE.SemanticChanges.LiteralMixed
