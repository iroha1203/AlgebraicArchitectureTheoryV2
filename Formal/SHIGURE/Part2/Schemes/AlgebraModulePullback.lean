import Formal.SHIGURE.Part2.Schemes.AlgebraModuleMaps
import Formal.SHIGURE.Part2.Schemes.AlgebraOperations
import Formal.SHIGURE.Part2.Families.SchemeTensorPullback
import Formal.SHIGURE.Part2.Schemes.StackAlgebraDirectImage
import Formal.SHIGURE.Part2.Schemes.TensorPullback
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentPullback
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentSheafAlgebras
import Formal.SHIGURE.Part2.Schemes.AffineAlgebraPresentations
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentZariski
import Formal.SHIGURE.Part2.Schemes.RelativeSpecAlgebraBaseChange

/-! # The actual underlying-module comparison for algebra pullback

Implementation notes: the comparison is the module-adjunction mate of
the original algebra-adjunction unit. Consequently its map is fixed before
any quasi-coherence or invertibility argument; quasi-coherence is the
original hypothesis used for the affine comparison.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

/-- Forgetting multiplication commutes with precomposition by an actual
algebra map, on the same original section maps. -/
theorem algebraUnderlyingDirectImageMap_comp_left {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A B : Under X.sheaf} {C : Under Y.sheaf}
    (a : A ⟶ B) (g : B ⟶ (pushforwardAlgebra f).obj C) :
    (algebraUnderlyingFunctor X).map a ≫ algebraUnderlyingDirectImageMap f g =
      algebraUnderlyingDirectImageMap f (a ≫ g) := by
  ext U x
  rfl

/-- Forgetting multiplication commutes with postcomposition through
actual direct image; both sides retain the original local ring maps. -/
theorem algebraUnderlyingDirectImageMap_comp_right {X Y : Scheme.{u}} (f : Y ⟶ X)
    {A : Under X.sheaf} {B C : Under Y.sheaf}
    (g : A ⟶ (pushforwardAlgebra f).obj B) (a : B ⟶ C) :
    algebraUnderlyingDirectImageMap f (g ≫ (pushforwardAlgebra f).map a) =
      algebraUnderlyingDirectImageMap f g ≫
        (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map a) := by
  ext U x
  rfl

/-- The comparison for every actual algebra sheaf is obtained from its
original algebra unit, followed by the module pullback adjunction. -/
def pullbackAlgebraUnderlyingMap {X Y : Scheme.{u}} (f : Y ⟶ X) (C : Under X.sheaf) :
    (Scheme.Modules.pullback f).obj (algebraUnderlyingModule C) ⟶
      algebraUnderlyingModule ((pullbackAlgebra f).obj C) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C))

/-- The comparison reads the specified original algebra unit under the
actual module adjunction. This fixes its provenance independently of any iso. -/
theorem pullbackAlgebraUnderlyingMap_homEquiv {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (pullbackAlgebraUnderlyingMap f C) =
        algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C) :=
  Equiv.apply_symm_apply _ _

/-- The canonical pullback comparison is natural in the original sheaf
algebra, using the naturality of its original algebra unit. -/
theorem pullbackAlgebraUnderlyingMap_naturality {X Y : Scheme.{u}} (f : Y ⟶ X)
    {C D : Under X.sheaf} (a : C ⟶ D) :
    (Scheme.Modules.pullback f).map ((algebraUnderlyingFunctor X).map a) ≫
        pullbackAlgebraUnderlyingMap f D =
      pullbackAlgebraUnderlyingMap f C ≫
        (algebraUnderlyingFunctor Y).map ((pullbackAlgebra f).map a) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  change (algebraUnderlyingFunctor X).map a ≫
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (algebraUnderlyingModule D) _
      (pullbackAlgebraUnderlyingMap f D) =
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (algebraUnderlyingModule C) _
      (pullbackAlgebraUnderlyingMap f C) ≫
      (Scheme.Modules.pushforward f).map ((algebraUnderlyingFunctor Y).map ((pullbackAlgebra f).map a))
  rw [pullbackAlgebraUnderlyingMap_homEquiv, pullbackAlgebraUnderlyingMap_homEquiv,
    algebraUnderlyingDirectImageMap_comp_left, ← algebraUnderlyingDirectImageMap_comp_right]
  exact congrArg (algebraUnderlyingDirectImageMap f) ((pullbackAlgebraAdjunction f).unit.naturality a)

/-- Assemble the actual component maps into the natural comparison of
pullback with forgetting multiplication. -/
def pullbackAlgebraUnderlyingComparison {X Y : Scheme.{u}} (f : Y ⟶ X) :
    algebraUnderlyingFunctor X ⋙ Scheme.Modules.pullback f ⟶
      pullbackAlgebra f ⋙ algebraUnderlyingFunctor Y where
  app := pullbackAlgebraUnderlyingMap f
  naturality := by
    intro C D a
    exact pullbackAlgebraUnderlyingMap_naturality f a

/-- The actual algebra-pullback identity is the unique left-adjoint
comparison corresponding to the existing pushforward identity. -/
def pullbackAlgebraId (X : Scheme.{u}) : pullbackAlgebra (𝟙 X) ≅ 𝟭 _ :=
  Adjunction.leftAdjointIdIso (pullbackAlgebraAdjunction (𝟙 X)) (pushforwardAlgebraId X)

/-- Unit normalization of the algebra identity constraint: its adjoint
is the original inverse direct-image identity. -/
theorem pullbackAlgebraId_homEquiv (X : Scheme.{u}) (C : Under X.sheaf) :
    (pullbackAlgebraAdjunction (𝟙 X)).homEquiv C C ((pullbackAlgebraId X).hom.app C) =
      (pushforwardAlgebraId X).inv.app C := by
  rw [Adjunction.homEquiv_unit]
  have h := unit_conjugateEquiv Adjunction.id (pullbackAlgebraAdjunction (𝟙 X))
    (Adjunction.leftAdjointIdIso (pullbackAlgebraAdjunction (𝟙 X)) (pushforwardAlgebraId X)).hom C
  rw [Adjunction.conjugateEquiv_leftAdjointIdIso_hom] at h
  simpa using h.symm

/-- Algebra pullback through two scheme maps is the unique comparison
corresponding to the actual composition of their direct images. -/
def pullbackAlgebraComp {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y) :
    pullbackAlgebra f ⋙ pullbackAlgebra g ≅ pullbackAlgebra (g ≫ f) :=
  Adjunction.leftAdjointCompIso (pullbackAlgebraAdjunction f) (pullbackAlgebraAdjunction g)
    (pullbackAlgebraAdjunction (g ≫ f)) (pushforwardAlgebraComp f g)

/-- The underlying-module comparison respects the actual identity
constraints on both algebra pullback and module pullback. -/
theorem pullbackAlgebraUnderlyingMap_id (X : Scheme.{u}) (C : Under X.sheaf) :
    pullbackAlgebraUnderlyingMap (𝟙 X) C ≫
        (algebraUnderlyingFunctor X).map ((pullbackAlgebraId X).hom.app C) =
      (Scheme.Modules.pullbackId X).hom.app (algebraUnderlyingModule C) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  change (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv
    (algebraUnderlyingModule C) _ (pullbackAlgebraUnderlyingMap (𝟙 X) C) ≫
      (Scheme.Modules.pushforward (𝟙 X)).map
        ((algebraUnderlyingFunctor X).map ((pullbackAlgebraId X).hom.app C)) =
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv
      (algebraUnderlyingModule C) (algebraUnderlyingModule C)
      ((Scheme.Modules.pullbackId X).hom.app (algebraUnderlyingModule C))
  rw [pullbackId_homEquiv, pullbackAlgebraUnderlyingMap_homEquiv,
    ← algebraUnderlyingDirectImageMap_comp_right]
  have unit := pullbackAlgebraId_homEquiv X C
  rw [Adjunction.homEquiv_unit] at unit
  rw [unit]
  ext U x
  rfl

/-- The actual inverse algebra composition comparison has precisely the
unit normalization of the existing direct-image composition. -/
theorem pullbackAlgebraComp_inv_unit {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (C : Under X.sheaf) :
    (pullbackAlgebraAdjunction (g ≫ f)).unit.app C ≫
        (pushforwardAlgebra (g ≫ f)).map ((pullbackAlgebraComp f g).inv.app C) =
      ((pullbackAlgebraAdjunction f).comp (pullbackAlgebraAdjunction g)).unit.app C ≫
        (pushforwardAlgebraComp f g).hom.app ((pullbackAlgebra g).obj ((pullbackAlgebra f).obj C)) := by
  have h := unit_conjugateEquiv
    ((pullbackAlgebraAdjunction f).comp (pullbackAlgebraAdjunction g))
    (pullbackAlgebraAdjunction (g ≫ f))
    (Adjunction.leftAdjointCompIso (pullbackAlgebraAdjunction f) (pullbackAlgebraAdjunction g)
      (pullbackAlgebraAdjunction (g ≫ f)) (pushforwardAlgebraComp f g)).inv C
  rw [Adjunction.conjugateEquiv_leftAdjointCompIso_inv] at h
  exact h.symm

/-- Composing two original direct-image algebra maps gives the same
module map as their actual composite over the composite scheme map. -/
theorem algebraUnderlyingDirectImageMap_comp {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    {A : Under X.sheaf} {B : Under Y.sheaf} {C : Under Z.sheaf}
    (a : A ⟶ (pushforwardAlgebra f).obj B) (b : B ⟶ (pushforwardAlgebra g).obj C) :
    algebraUnderlyingDirectImageMap f a ≫
        (Scheme.Modules.pushforward f).map (algebraUnderlyingDirectImageMap g b) ≫
        (Scheme.Modules.pushforwardComp g f).hom.app (algebraUnderlyingModule C) =
      algebraUnderlyingDirectImageMap (g ≫ f)
        (a ≫ (pushforwardAlgebra f).map b ≫ (pushforwardAlgebraComp f g).hom.app C) := by
  ext U x
  rfl

/-- Iterated canonical comparisons read the composition of the two
original algebra units under the composed module adjunction. -/
theorem pullbackAlgebraUnderlyingMap_comp_homEquiv {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (C : Under X.sheaf) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.pullbackPushforwardAdjunction g)).homEquiv _ _
      ((Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C) ≫
        pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C)) =
      algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C) ≫
        (Scheme.Modules.pushforward f).map
          (algebraUnderlyingDirectImageMap g
            ((pullbackAlgebraAdjunction g).unit.app ((pullbackAlgebra f).obj C))) := by
  rw [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (algebraUnderlyingModule C) _
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
      ((Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C) ≫
        pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C))) = _
  rw [Adjunction.homEquiv_naturality_left,
    pullbackAlgebraUnderlyingMap_homEquiv, Adjunction.homEquiv_naturality_right,
    pullbackAlgebraUnderlyingMap_homEquiv]

/-- The original comparison respects composition of test maps, using
the actual algebra and module composition constraints in inverse form. -/
theorem pullbackAlgebraUnderlyingMap_comp_inv {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (C : Under X.sheaf) :
    pullbackAlgebraUnderlyingMap (g ≫ f) C ≫
        (algebraUnderlyingFunctor Z).map ((pullbackAlgebraComp f g).inv.app C) =
      (Scheme.Modules.pullbackComp g f).inv.app (algebraUnderlyingModule C) ≫
        (Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C) ≫
        pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C) := by
  let t := (Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C) ≫
    pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C)
  have normalized :
      (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _
        ((Scheme.Modules.pullbackComp g f).inv.app (algebraUnderlyingModule C) ≫ t) =
      algebraUnderlyingDirectImageMap (g ≫ f)
        (((pullbackAlgebraAdjunction f).comp (pullbackAlgebraAdjunction g)).unit.app C ≫
          (pushforwardAlgebraComp f g).hom.app ((pullbackAlgebra g).obj ((pullbackAlgebra f).obj C))) := by
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc, pullbackComp_inv_unit]
    rw [Category.assoc, ← (Scheme.Modules.pushforwardComp g f).hom.naturality t]
    rw [← Category.assoc, ← Adjunction.homEquiv_unit]
    rw [pullbackAlgebraUnderlyingMap_comp_homEquiv, Category.assoc,
      algebraUnderlyingDirectImageMap_comp, Adjunction.comp_unit_app]
    simp only [Category.assoc]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  change (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv
    (algebraUnderlyingModule C) _ (pullbackAlgebraUnderlyingMap (g ≫ f) C) ≫
      (Scheme.Modules.pushforward (g ≫ f)).map
        ((algebraUnderlyingFunctor Z).map ((pullbackAlgebraComp f g).inv.app C)) =
    (Scheme.Modules.pullbackPushforwardAdjunction (g ≫ f)).homEquiv _ _
      ((Scheme.Modules.pullbackComp g f).inv.app (algebraUnderlyingModule C) ≫ t)
  rw [pullbackAlgebraUnderlyingMap_homEquiv, normalized,
    ← algebraUnderlyingDirectImageMap_comp_right]
  exact congrArg (algebraUnderlyingDirectImageMap (g ≫ f)) (pullbackAlgebraComp_inv_unit f g C)

/-- The module-adjunction unit followed by the canonical comparison is
the underlying map of the original algebra-adjunction unit. -/
theorem pullbackAlgebraUnderlyingMap_moduleUnit {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (algebraUnderlyingModule C) ≫
      (Scheme.Modules.pushforward f).map (pullbackAlgebraUnderlyingMap f C) =
        algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C) := by
  have h := pullbackAlgebraUnderlyingMap_homEquiv f C
  rw [Adjunction.homEquiv_unit] at h
  exact h

/-- The actual algebra unit is preserved by the underlying-module
comparison, with the canonical pullback of the structure-sheaf module. -/
theorem pullbackAlgebraUnderlyingMap_unit {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) :
    (Scheme.Modules.pullback f).map (algebraUnitMap C) ≫ pullbackAlgebraUnderlyingMap f C =
      (SHIGURE.RealizationFamilies.unitModulePullbackIso f).hom ≫
        algebraUnitMap ((pullbackAlgebra f).obj C) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    pullbackAlgebraUnderlyingMap_homEquiv,
    SHIGURE.RealizationFamilies.unitModulePullbackIso_homEquiv]
  have h := algebraUnderlyingMap_unit ((pullbackAlgebraAdjunction f).unit.app C)
  change algebraUnitMap C ≫
    algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C) =
      algebraUnitMap ((pushforwardAlgebra f).obj ((pullbackAlgebra f).obj C)) at h
  exact h.trans (algebraUnitMap_pushforward f ((pullbackAlgebra f).obj C))

/-- The canonical tensor multiplication is preserved by the actual
underlying-module comparison, before any claim of invertibility. -/
theorem pullbackAlgebraUnderlyingMap_mul {X Y : Scheme.{u}} (f : Y ⟶ X)
    (C : Under X.sheaf) :
    (Scheme.Modules.pullback f).map (algebraMulMap C) ≫ pullbackAlgebraUnderlyingMap f C =
      pullbackTensorMap f (algebraUnderlyingModule C) (algebraUnderlyingModule C) ≫
        tensorModuleMap (pullbackAlgebraUnderlyingMap f C) (pullbackAlgebraUnderlyingMap f C) ≫
        algebraMulMap ((pullbackAlgebra f).obj C) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    pullbackAlgebraUnderlyingMap_homEquiv, pullbackTensorMap_homEquiv]
  rw [Functor.map_comp, Category.assoc, ← pushforwardTensorMap_naturality_assoc,
    ← Category.assoc, ← tensorModuleMap_comp,
    pullbackAlgebraUnderlyingMap_moduleUnit]
  have h := algebraUnderlyingMap_mul ((pullbackAlgebraAdjunction f).unit.app C)
  change algebraMulMap C ≫
    algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C) =
      tensorModuleMap
        (algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C))
        (algebraUnderlyingDirectImageMap f ((pullbackAlgebraAdjunction f).unit.app C)) ≫
        algebraMulMap ((pushforwardAlgebra f).obj ((pullbackAlgebra f).obj C)) at h
  rw [h, algebraMulMap_pushforward]

/-- The existing localization algebra has an actual algebra
presentation on every affine open, obtained from its chart pullback square. -/
def QuasiCoherentAlgebra.algebraSheaf_affinePresentation {X : Scheme.{u}}
    (Q : QuasiCoherentAlgebra X) (U : X.affineOpens) :
    (pullbackAlgebra U.2.fromSpec).obj Q.algebraSheaf ≅ directImageStructure
      (Spec.map (Q.algebra.app (op ⟨U.1, U.2⟩))) := by
  let W : X.AffineZariskiSite := ⟨U.1, U.2⟩
  let a := Q.algebra.app (op W)
  have square : CategoryTheory.IsPullback (Q.chart W) (Spec.map a) Q.projection U.2.fromSpec := by
    refine ((Q.isPullback_chart W).flip).of_iso (Iso.refl _) (Iso.refl _)
      U.2.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · change (Spec.map a ≫ U.2.isoSpec.inv) ≫ U.2.isoSpec.hom = 𝟙 _ ≫ Spec.map a
      simp
    · simp
    · change U.1.ι ≫ 𝟙 X = U.2.isoSpec.hom ≫ U.2.fromSpec
      rw [IsAffineOpen.fromSpec, ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  let p := affinePullbackAlgebra_isPushout square
  letI := p.hasPushout
  exact Under.isoMk p.isoPushout.symm p.inr_isoPushout_inv

/-- The actual algebra sheaf reconstructed by B.7 has a quasi-coherent
underlying module. Its affine presentations come from the constructed chart
squares and the given localization algebra, with no new certificate. -/
theorem QuasiCoherentAlgebra.algebraSheaf_quasiCoherent {X : Scheme.{u}}
    (Q : QuasiCoherentAlgebra X) : IsQuasiCoherentSheafAlgebra Q.algebraSheaf := by
  apply (isQuasiCoherentSheafAlgebra_iff_eachAlgebraPresentation Q.algebraSheaf).mpr
  intro U
  exact ⟨Q.sections.obj (op ⟨U.1, U.2⟩), Q.algebra.app (op ⟨U.1, U.2⟩),
    ⟨Q.algebraSheaf_affinePresentation U⟩⟩

/-- Actual algebra pullback preserves quasi-coherence. The underlying
module is obtained from the proved affine presentation of the actual B.7
base-change algebra, transported through its constructed algebra isomorphism. -/
theorem IsQuasiCoherentSheafAlgebra.pullback {X Y : Scheme.{u}}
    {C : Under X.sheaf} (qc : IsQuasiCoherentSheafAlgebra C) (f : Y ⟶ X) :
    IsQuasiCoherentSheafAlgebra ((pullbackAlgebra f).obj C) := by
  let Q := QuasiCoherentAlgebra.ofSheaf C qc
  let e : (pullbackAlgebra f).obj C ≅ (Q.baseChange f).algebraSheaf :=
    (pullbackAlgebra f).mapIso (QuasiCoherentAlgebra.ofSheaf_algebraSheafIso C qc).symm ≪≫
      Q.baseChangeAlgebraIso f
  exact IsQuasiCoherentModule.ofIso ((algebraUnderlyingFunctor Y).mapIso e.symm)
    (Q.baseChange f).algebraSheaf_quasiCoherent

section UnderlyingOpenRestriction

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

/-- Actual ring-sheaf restriction along the open image functor. -/
private abbrev openRestrictionRingSheaf : (X : TopCat).Sheaf CommRingCat.{u} ⥤ (Y : TopCat).Sheaf CommRingCat.{u} :=
  f.opensFunctor.sheafPushforwardContinuous CommRingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)

/-- Open restriction and direct image form their actual ring-sheaf adjunction. -/
private def openRestrictionRingAdjunction :
    openRestrictionRingSheaf f ⊣ TopCat.Sheaf.pushforward CommRingCat f.base :=
  ((f.isOpenEmbedding.isOpenMap.adjunction).op.whiskerLeft CommRingCat.{u}).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology X) _)
    (fullyFaithfulSheafToPresheaf (Opens.grothendieckTopology Y) _)
    (Iso.refl _) (Iso.refl _)

/-- The scheme structure sheaf identifies with its open restriction. -/
private def openRestrictionStructureIso :
    Y.sheaf ≅ (openRestrictionRingSheaf f).obj X.sheaf :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun U => (f.appIso U.unop).symm)
      (fun i => f.appIso_inv_naturality i))

/-- Restrict the actual algebra rings and transport their coefficient action. -/
private def openRestrictionAlgebra : Under X.sheaf ⥤ Under Y.sheaf :=
  Under.post (openRestrictionRingSheaf f) ⋙ Under.map (openRestrictionStructureIso f).hom

/-- The ring restriction unit uses the original scheme scalar map. -/
private theorem openRestrictionRing_unit_comp (U : X.Opens) :
    ((openRestrictionRingAdjunction f).unit.app X.sheaf).val.app (op U) ≫
      (openRestrictionStructureIso f).inv.val.app (op (f ⁻¹ᵁ U)) = f.app U := by
  have h := (f.app_appIso_inv U).symm
  change ((openRestrictionRingAdjunction f).unit.app X.sheaf).val.app (op U) ≫
    (f.appIso (f ⁻¹ᵁ U)).hom = f.app U
  have same : ((openRestrictionRingAdjunction f).unit.app X.sheaf).val.app (op U) =
      X.presheaf.map (homOfLE (f.image_preimage_le U)).op := by
    rfl
  calc
    _ = (f.app U ≫ (f.appIso (f ⁻¹ᵁ U)).inv) ≫ (f.appIso (f ⁻¹ᵁ U)).hom :=
      congrArg (· ≫ (f.appIso (f ⁻¹ᵁ U)).hom) (same.trans h)
    _ = _ := by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The restricted algebra is left adjoint to the original direct image. -/
private def openRestrictionAlgebraAdjunction : openRestrictionAlgebra f ⊣ pushforwardAlgebra f := by
  let a := (Under.postAdjunctionLeft (openRestrictionRingAdjunction f)).comp
    (Under.mapIso (openRestrictionStructureIso f)).toAdjunction
  refine a.ofNatIsoRight (NatIso.ofComponents (fun B => Under.isoMk (.refl _) ?_) ?_)
  · apply Sheaf.hom_ext
    ext1
    funext U
    change (((openRestrictionRingAdjunction f).unit.app X.sheaf).val.app U ≫
      ((openRestrictionStructureIso f).inv.val.app (op (f ⁻¹ᵁ U.unop)) ≫ B.hom.val.app _)) ≫
      𝟙 _ = f.app U.unop ≫ B.hom.val.app _
    rw [Category.comp_id, ← Category.assoc, openRestrictionRing_unit_comp]
  · intro A B g
    ext
    simp [pushforwardAlgebra]

/-- Compare actual open restriction with algebra pullback by adjoint uniqueness. -/
private def openRestrictionAlgebraIsoPullback : openRestrictionAlgebra f ≅ pullbackAlgebra f :=
  (openRestrictionAlgebraAdjunction f).leftAdjointUniq (pullbackAlgebraAdjunction f)

/-- Open algebra restriction has the original restricted underlying module. -/
private def openRestrictionUnderlyingIso (C : Under X.sheaf) :
    algebraUnderlyingModule ((openRestrictionAlgebra f).obj C) ≅
      (algebraUnderlyingModule C).restrict f :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun _ => .refl _) (fun _ _ _ => by simp; rfl))

/-- The restricted underlying-module isomorphism has the original
restricted algebra unit as its module-adjunction normalization. -/
private theorem openRestrictionUnderlyingIso_homEquiv (C : Under X.sheaf) :
    (Scheme.Modules.restrictAdjunction f).homEquiv (algebraUnderlyingModule C) _
      (openRestrictionUnderlyingIso f C).inv =
        algebraUnderlyingDirectImageMap f ((openRestrictionAlgebraAdjunction f).unit.app C) := by
  rw [Adjunction.homEquiv_unit]
  ext U x
  rfl

/-- The actual restriction-to-pullback constraint retains the original
module pullback unit; no algebra quasi-coherence is used in this step. -/
private theorem openModuleRestriction_homEquiv (M : X.Modules) :
    (Scheme.Modules.restrictAdjunction f).homEquiv M _
      ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M) =
        (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M := by
  rw [Adjunction.homEquiv_unit]
  exact restrictFunctorIsoPullback_unit_eq f M

/-- The canonical underlying comparison agrees with actual open
restriction after its two independently constructed adjoint comparisons. -/
private theorem pullbackAlgebraUnderlyingMap_open_normalization (C : Under X.sheaf) :
    (Scheme.Modules.restrictFunctorIsoPullback f).hom.app (algebraUnderlyingModule C) ≫
        pullbackAlgebraUnderlyingMap f C =
      (openRestrictionUnderlyingIso f C).inv ≫
        (algebraUnderlyingFunctor Y).map ((openRestrictionAlgebraIsoPullback f).hom.app C) := by
  apply ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    openModuleRestriction_homEquiv, openRestrictionUnderlyingIso_homEquiv,
    pullbackAlgebraUnderlyingMap_moduleUnit, ← algebraUnderlyingDirectImageMap_comp_right]
  exact congrArg (algebraUnderlyingDirectImageMap f)
    (Adjunction.unit_leftAdjointUniq_hom_app (openRestrictionAlgebraAdjunction f)
      (pullbackAlgebraAdjunction f) C).symm

/-- The actual algebra and module pullbacks have the same underlying
module on an open immersion, for every sheaf algebra. -/
theorem pullbackAlgebraUnderlyingMap_isIso_of_isOpenImmersion (C : Under X.sheaf) :
    IsIso (pullbackAlgebraUnderlyingMap f C) := by
  haveI : IsIso ((openRestrictionUnderlyingIso f C).inv ≫
      (algebraUnderlyingFunctor Y).map ((openRestrictionAlgebraIsoPullback f).hom.app C)) :=
    inferInstance
  exact IsIso.of_isIso_fac_left (pullbackAlgebraUnderlyingMap_open_normalization f C)

end UnderlyingOpenRestriction

/-- Invertibility of the canonical comparison is invariant under an
actual isomorphism of the original sheaf algebras. -/
private theorem underlyingMap_isIso_of_algebraIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    {C D : Under X.sheaf} (e : C ≅ D) (h : IsIso (pullbackAlgebraUnderlyingMap f C)) :
    IsIso (pullbackAlgebraUnderlyingMap f D) := by
  letI := h
  exact IsIso.of_isIso_fac_left (pullbackAlgebraUnderlyingMap_naturality f e.hom)

/-- Composition of two invertible actual comparisons is invertible,
using their already proved compatibility with both pullback constraints. -/
private theorem underlyingMap_comp_isIso {X Y Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (C : Under X.sheaf) (hf : IsIso (pullbackAlgebraUnderlyingMap f C))
    (hg : IsIso (pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C))) :
    IsIso (pullbackAlgebraUnderlyingMap (g ≫ f) C) := by
  letI := hf
  letI := hg
  exact IsIso.of_isIso_fac_right (pullbackAlgebraUnderlyingMap_comp_inv f g C)

/-- Composite invertibility detects the comparison after restricting
its target, once the open comparison on the pulled-back algebra is known. -/
private theorem underlyingMap_pullback_isIso_of_comp {X Y Z : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (C : Under X.sheaf)
    (hcomp : IsIso (pullbackAlgebraUnderlyingMap (g ≫ f) C))
    (hg : IsIso (pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C))) :
    IsIso ((Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C)) := by
  letI := hcomp
  letI := hg
  haveI : IsIso ((Scheme.Modules.pullbackComp g f).inv.app (algebraUnderlyingModule C) ≫
      (Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C) ≫
        pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C)) := by
    rw [← pullbackAlgebraUnderlyingMap_comp_inv]
    infer_instance
  haveI : IsIso ((Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C) ≫
      pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C)) :=
    IsIso.of_isIso_comp_left
      ((Scheme.Modules.pullbackComp g f).inv.app (algebraUnderlyingModule C))
      ((Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C) ≫
        pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C))
  exact IsIso.of_isIso_comp_right
    ((Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C))
    (pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C))

/-- Local-to-global API: a proof on actual affine algebra presentations
and the proved open comparisons suffice for the canonical comparison on every
quasi-coherent algebra, transporting the affine comparisons through actual
algebra isomorphisms and the canonical open comparisons. -/
theorem pullbackAlgebraUnderlyingMap_isIso_of_affine
    (affineIso : ∀ {R S A : CommRingCat.{u}} (a : R ⟶ S) (b : R ⟶ A),
      IsIso (pullbackAlgebraUnderlyingMap (Spec.map a) (directImageStructure (Spec.map b))))
    {X Y : Scheme.{u}} (f : Y ⟶ X) {C : Under X.sheaf}
    (qc : IsQuasiCoherentSheafAlgebra C) : IsIso (pullbackAlgebraUnderlyingMap f C) := by
  apply moduleMap_isIso_of_affineNeighborhoods
  intro y
  obtain ⟨U, hfy⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top X).ge (Set.mem_univ (f y)))
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hfy (f ⁻¹ᵁ U.1).isOpen
  let a := f.appLE U.1 V hVU
  let g := hV.fromSpec
  let j := U.property.fromSpec
  have square : Spec.map a ≫ j = g ≫ f :=
    IsAffineOpen.SpecMap_appLE_fromSpec f U.property hV hVU
  let e := quasiCoherentAlgebra_affinePresentation C qc U.property
  have ha : IsIso (pullbackAlgebraUnderlyingMap (Spec.map a) ((pullbackAlgebra j).obj C)) :=
    underlyingMap_isIso_of_algebraIso (Spec.map a) e.symm
      (affineIso a (C.hom.val.app (op U.1)))
  have hj : IsIso (pullbackAlgebraUnderlyingMap j C) :=
    pullbackAlgebraUnderlyingMap_isIso_of_isOpenImmersion j C
  have composite : IsIso (pullbackAlgebraUnderlyingMap (g ≫ f) C) := by
    rw [← square]
    exact underlyingMap_comp_isIso j (Spec.map a) C hj ha
  have hg : IsIso (pullbackAlgebraUnderlyingMap g ((pullbackAlgebra f).obj C)) :=
    pullbackAlgebraUnderlyingMap_isIso_of_isOpenImmersion g _
  have pulled : IsIso ((Scheme.Modules.pullback g).map (pullbackAlgebraUnderlyingMap f C)) :=
    underlyingMap_pullback_isIso_of_comp f g C composite hg
  exact ⟨⟨V, hV⟩, hyV,
    (NatIso.isIso_map_iff (Scheme.Modules.restrictFunctorIsoPullback g)
      (pullbackAlgebraUnderlyingMap f C)).2 pulled⟩

end SHIGURE.SchemeDescent
