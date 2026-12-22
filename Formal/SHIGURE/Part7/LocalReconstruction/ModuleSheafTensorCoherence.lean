import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorPullback
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafTensorLaws
import Formal.SHIGURE.Part7.LocalReconstruction.ModuleSheafCoherence

/-! # Coherence and coefficient change of the reconstructed models (Theorem 22.2a)

## Implementation notes

The unit and composition constraints satisfy the two unit laws and the
three-stage comparison as maps of structured tables. Over any pair of
affine opens related by a scheme map, the primitive structure agrees with
extension of scalars. Rank and Law tests are preserved by the resulting
coefficient changes, so these comparisons apply to the specified models.
-/

noncomputable section

universe u

namespace SHIGURE.Reconstruction.ModuleSheaf.TensorTables

open AlgebraicGeometry CategoryTheory SchemeDescent RealizationFamilies

variable {X Y Z W : Scheme.{u}} {σ : Signature.{u}}

/-- The unit on the target scheme is respected by pullback. -/
theorem map_unit (f : Y ⟶ X) (A : TensorTables X σ) :
    (pullback f).map (unit A).hom =
      (composite f (𝟙 X) A).hom ≫ (transport (Category.comp_id f) A).hom := by
  apply Hom.ext
  intro s
  simp only [comp_onSort, unit_onSort, composite_onSort, pullback_map_onSort, transport_onSort]
  exact ModuleSheaf.map_unit f (A.carrier s)

/-- The unit on the source scheme satisfies the other unit law. -/
theorem unit_pullback (f : Y ⟶ X) (A : TensorTables X σ) :
    (unit ((pullback f).obj A)).hom =
      (composite (𝟙 Y) f A).hom ≫ (transport (Category.id_comp f) A).hom := by
  apply Hom.ext
  intro s
  simp only [comp_onSort, unit_onSort, composite_onSort, transport_onSort]
  exact ModuleSheaf.unit_pullback f (A.carrier s)

/-- The two composites through three different coefficient changes agree. -/
theorem associativity (q : W ⟶ Z) (f : Z ⟶ Y) (g : Y ⟶ X) (A : TensorTables X σ) :
    (pullback q).map (composite f g A).hom ≫ (composite q (f ≫ g) A).hom =
      (composite q f ((pullback g).obj A)).hom ≫ (composite (q ≫ f) g A).hom ≫
        (transport (Category.assoc q f g) A).hom := by
  apply Hom.ext
  intro s
  simp only [comp_onSort, composite_onSort, pullback_map_onSort, transport_onSort]
  exact ModuleSheaf.associativity q f g (A.carrier s)

/-- The actual extension of the affine tables agrees, for operations and
quantities as well as carriers, with the tables read after pullback. -/
noncomputable def affinePullbackIso (f : Y ⟶ X) (A : TensorTables X σ) (U : X.affineOpens)
    (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
    TensorRealization.extendStructure Γ(X, U.1) Γ(Y, V.1) (A.onOpen U.1).assemble ≅
      (((pullback f).obj A).onOpen V.1).assemble := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  refine eqToIso (congrArg (TensorRealization.extendStructure Γ(X, U.1) Γ(Y, V.1))
      (A.onOpen_assemble U.1)) ≪≫
    schemeStructurePullbackSectionsIso f A.assemble U V inside ≪≫ eqToIso ?_
  exact (congrArg (fun M : QuasiCoherentSchemeTensorStructure Y σ =>
    sectionsStructure M.obj V.1) (assemble_pullback f A).symm).trans
      (((pullback f).obj A).onOpen_assemble V.1).symm

variable {k : Type u} [CommRing k] (P : AffineLawPresentation k σ) (n : σ.SortType → ℕ)
  (b : X ⟶ Spec (CommRingCat.of k))

/-- Testing on affine opens suffices even when arbitrary changes of test
scheme are permitted. The tensor and polynomial clauses keep all scalars. -/
theorem laws_iff_all_tests (A : TensorTables X σ) :
    Laws P b A ↔ ∀ (Y : Scheme.{u}) (f : Y ⟶ X), Laws P (f ≫ b) ((pullback f).obj A) := by
  rw [laws_iff]
  change SatisfiesSchemeLaws P b A.assemble.obj ↔ _
  rw [satisfiesSchemeLaws_iff_all_test_schemes P b A.assemble]
  refine forall_congr' fun Y => forall_congr' fun f => ?_
  rw [laws_iff]
  change _ ↔ SatisfiesSchemeLaws P (f ≫ b) ((pullback f).obj A).assemble.obj
  rw [assemble_pullback]
  rfl

/-- A specified model stays a model under any change of test scheme. -/
theorem conditions_pullback (f : Y ⟶ X) (A : Models P n b) :
    conditions P n (f ≫ b) ((pullback f).obj A.obj) := by
  apply (conditions_iff P n (f ≫ b) _).mpr
  change schemeRealizationProperty P n (f ≫ b) ((pullback f).obj A.obj).assemble.obj
  rw [assemble_pullback]
  exact ((schemeRealizationPullback P n b f).obj ((modelAssembly P n b).obj A)).property

/-- Pullback on the full category of table models. -/
def modelPullback (f : Y ⟶ X) : Models P n b ⥤ Models P n (f ≫ b) where
  obj A := ⟨(pullback f).obj A.obj, conditions_pullback P n b f A⟩
  map m := ObjectProperty.homMk ((pullback f).map m.hom)
  map_id A := ObjectProperty.hom_ext _ ((pullback f).map_id A.obj)
  map_comp m p := ObjectProperty.hom_ext _ ((pullback f).map_comp m.hom p.hom)

/-- Transport along an equality of base maps only changes the proof that
the table satisfies the prescribed tests. -/
def modelRebase {a b : X ⟶ Spec (CommRingCat.of k)} (h : a = b) :
    Models P n a ⥤ Models P n b where
  obj A := ⟨A.obj, h ▸ A.property⟩
  map m := ObjectProperty.homMk m.hom
  map_id _ := ObjectProperty.hom_ext _ rfl
  map_comp _ _ := ObjectProperty.hom_ext _ rfl

/-- The identity natural isomorphism on models over the specified base. -/
def modelUnit :
    modelPullback P n b (𝟙 X) ⋙ modelRebase P n (Category.id_comp b) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (unit A.obj))
    (fun m => ObjectProperty.hom_ext _ (unit_natural m.hom))

/-- The two-stage natural isomorphism on models over the specified base. -/
def modelComp (f : Z ⟶ Y) (g : Y ⟶ X) :
    (modelPullback P n b g ⋙ modelPullback P n (g ≫ b) f) ⋙
        modelRebase P n (Category.assoc f g b).symm ≅ modelPullback P n b (f ≫ g) :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (composite f g A.obj))
    (fun m => ObjectProperty.hom_ext _ (composite_natural f g m.hom))

/-- The action of the model unit on any sort is the module unit. -/
theorem modelUnit_onSort (A : Models P n b) (s : σ.SortType) :
    ((modelUnit P n b).hom.app A).hom.onSort s = (ModuleSheaf.unit (A.obj.carrier s)).hom :=
  unit_onSort A.obj s

/-- The action of the model composition constraint on any sort is the
canonical two-stage pullback comparison on modules. -/
theorem modelComp_onSort (f : Z ⟶ Y) (g : Y ⟶ X) (A : Models P n b) (s : σ.SortType) :
    ((modelComp P n b f g).hom.app A).hom.onSort s =
      (ModuleSheaf.composite f g (A.obj.carrier s)).hom :=
  composite_onSort f g A.obj s

/-- The comparison with actual realization pullback respects every
morphism of models, including non-invertible ones. -/
def modelComparison (f : Y ⟶ X) :
    modelPullback P n b f ⋙ modelAssembly P n (f ≫ b) ≅
      modelAssembly P n b ⋙ schemeRealizationPullback P n b f :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _
    ((ObjectProperty.ι (fun E : SchemeTensorStructure Y σ =>
      ∀ s, IsQuasiCoherentModule (E.carrier s))).mapIso (comparison f A.obj)))
    (fun m => ObjectProperty.hom_ext _ (congrArg (fun t => t.hom) (comparison_natural f m.hom)))

end SHIGURE.Reconstruction.ModuleSheaf.TensorTables
