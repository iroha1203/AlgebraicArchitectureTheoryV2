import Formal.SHIGURE.Part2.MinimalScheme.ModuleMapGeometry
import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraSheaf
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Bundles of actual morphisms between finite locally free sheaves

The observation bundle in Theorem 6.12 is the relative spectrum of the
symmetric algebra on the actual scalar-coefficient sheaf.

## Implementation notes

Dual evaluation and finite projective biduality identify scalar maps from
`Nᵛ ⊗ M` with actual morphisms `M ⟶ N`. All comparisons use actual module
sheaves, their symmetric algebra, and the existing relative spectrum.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent
open CategoryTheory.MonoidalCategory
open scoped TensorProduct

noncomputable section

universe u

variable {X : Scheme.{u}}

private abbrev bundleSectionSmul (N : X.Modules) (U : X.Opens)
    (r : Γ(X, U)) (m : Γ(N, U)) : Γ(N, U) := r • m

/-- A local section determines evaluation on every local dual section. -/
private def bidualLocal (M : X.Modules) (U : X.Opens) (m : M.val.obj (op U)) :
    (dualModule (dualModule M)).val.obj (op U) :=
  ⟨fun V =>
    { toFun := fun a => moduleHomEval M (unitModule X) V.left a (M.val.map V.hom.op m)
      map_add' := by intro a b; rfl
      map_smul' := by
        intro r a
        change (moduleHomEval M (unitModule X) V.left (r • a)) _ = _
        rw [map_smul]
        rfl }, by
    intro V W i a
    change (unitModule X).presheaf.map i.left.op
        (moduleHomEval M (unitModule X) V.left a (M.val.map V.hom.op m)) =
      moduleHomEval M (unitModule X) W.left ((dualModule M).presheaf.map i.left.op a)
        (M.val.map W.hom.op m)
    rw [← moduleHomEval_restrict]
    congr 1
    exact (M.val.map_comp_apply V.hom.op i.left.op m).symm.trans
      (by rw [← op_comp, Over.w i]; rfl)⟩

/-- Canonical evaluation into the sheaf bidual, defined on actual local linear maps. -/
def moduleBidualMap (M : X.Modules) : M ⟶ dualModule (dualModule M) where
  val :=
    { app U := ModuleCat.ofHom
        { toFun := bidualLocal M U.unop
          map_add' := by
            intro m n
            apply Subtype.ext
            funext V
            ext a
            change moduleHomEval M (unitModule X) V.left a (M.val.map V.hom.op (m + n)) = _
            rw [map_add, map_add]
            rfl
          map_smul' := by
            intro r m
            apply Subtype.ext
            funext V
            ext a
            change moduleHomEval M (unitModule X) V.left a (M.val.map V.hom.op (r • m)) = _
            change moduleHomEval M (unitModule X) V.left a (M.val.map V.hom.op (r • m)) =
              bundleSectionSmul (unitModule X) V.left (X.presheaf.map V.hom.op r)
                (moduleHomEval M (unitModule X) V.left a (M.val.map V.hom.op m))
            rw [M.val.map_smul]
            exact (moduleHomEval M (unitModule X) V.left a).map_smul
              (X.presheaf.map V.hom.op r) (M.val.map V.hom.op m) }
      naturality {U V} i := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        apply Subtype.ext
        funext W
        ext a
        change moduleHomEval M (unitModule X) W.left a
            (M.val.map W.hom.op (M.val.map i m)) =
          moduleHomEval M (unitModule X) W.left a (M.val.map (W.hom ≫ i.unop).op m)
        rw [op_comp, M.val.map_comp]
        rfl }

/-- On an open, the bidual map evaluates the actual dual section on the original section. -/
theorem moduleBidualMap_eval (M : X.Modules) (U : X.Opens)
    (m : M.val.obj (op U)) (a : (dualModule M).val.obj (op U)) :
    moduleHomEval (dualModule M) (unitModule X) U
      ((moduleBidualMap M).val.app (op U) m) a = moduleHomEval M (unitModule X) U a m := by
  change moduleHomEval M (unitModule X) U a (M.val.map (𝟙 U).op m) = _
  rw [op_id, M.val.map_id]
  rfl

/-- The affine coefficient module of a finite locally free sheaf is finite projective. -/
private theorem affineSections_finiteProjective (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) :
    CoefficientDescent.FiniteLocallyFree Γ(X, U.1) (M.val.obj (op U.1)) := by
  obtain ⟨N, hn, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM U
  let a := affinePresentationSectionsIso U.property M N e
  letI := hn.finitePresentation
  letI := hn.projective
  exact CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨Module.Finite.equiv a.toLinearEquiv, Module.Projective.of_equiv a.toLinearEquiv⟩

/-- On affine opens the canonical sheaf bidual map is the ordinary finite projective evaluation isomorphism. -/
private theorem moduleBidualMap_affine_bijective (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) :
    Function.Bijective ((moduleBidualMap M).val.app (op U.1)).hom := by
  let hD := dualModule_isFiniteLocallyFree M hM
  let e := dualAffineSectionsEquiv M hM U
  let d := dualAffineSectionsEquiv (dualModule M) hD U
  let c := d.trans e.symm.dualMap
  letI := (affineSections_finiteProjective M hM U).finitePresentation
  letI := (affineSections_finiteProjective M hM U).projective
  have equal : c.toLinearMap.comp ((moduleBidualMap M).val.app (op U.1)).hom =
      Module.Dual.eval Γ(X, U.1) (M.val.obj (op U.1)) := by
    apply LinearMap.ext
    intro m
    apply LinearMap.ext
    intro l
    change moduleHomEval (dualModule M) (unitModule X) U.1
      ((moduleBidualMap M).val.app (op U.1) m) (e.symm l) = l m
    rw [moduleBidualMap_eval]
    change e (e.symm l) m = l m
    rw [e.apply_symm_apply]
  apply (c.bijective.of_comp_iff' _).mp
  change Function.Bijective (c.toLinearMap.comp ((moduleBidualMap M).val.app (op U.1)).hom)
  rw [equal]
  exact Module.bijective_dual_eval _ _

/-- An actual module map whose affine-section maps are bijective is invertible. -/
private theorem moduleMap_isIso_of_affine_bijective {M N : X.Modules} (f : M ⟶ N)
    (hf : ∀ U : X.affineOpens, Function.Bijective (f.val.app (op U.1)).hom) : IsIso f := by
  let B := fun U : X.affineOpens => U.1
  have basis : TopologicalSpace.Opens.IsBasis (Set.range B) := by
    dsimp only [B]
    simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using X.isBasis_affineOpens
  let G := (inducedFunctor B).op
  let r := Functor.whiskerLeft G f.mapPresheaf
  letI : ∀ U, IsIso (r.app U) := fun U =>
    (ConcreteCategory.isIso_iff_bijective _).mpr (hf U.unop)
  letI : IsIso r := NatIso.isIso_of_isIso_app r
  let backwards := TopCat.Sheaf.restrictHomEquivHom N.presheaf
    ⟨M.presheaf, M.isSheaf⟩ basis (inv r)
  haveI : IsIso f.mapPresheaf := by
    refine ⟨⟨backwards, ?_, ?_⟩⟩
    · apply TopCat.Sheaf.hom_ext M.presheaf ⟨M.presheaf, M.isSheaf⟩ basis
      intro U
      change f.mapPresheaf.app (op (B U)) ≫ backwards.app (op (B U)) = 𝟙 _
      rw [TopCat.Sheaf.extend_hom_app]
      exact (asIso r).hom_inv_id_app (op U)
    · apply TopCat.Sheaf.hom_ext N.presheaf ⟨N.presheaf, N.isSheaf⟩ basis
      intro U
      change backwards.app (op (B U)) ≫ f.mapPresheaf.app (op (B U)) = 𝟙 _
      rw [TopCat.Sheaf.extend_hom_app]
      exact (asIso r).inv_hom_id_app (op U)
  haveI : IsIso ((Scheme.Modules.toPresheaf X).map f) := by
    change IsIso f.mapPresheaf
    infer_instance
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

/-- Finite locally free sheaves are canonically isomorphic to their actual sheaf bidual. -/
def moduleBidualIso (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) :
    M ≅ dualModule (dualModule M) := by
  letI := moduleMap_isIso_of_affine_bijective (moduleBidualMap M)
    (moduleBidualMap_affine_bijective M hM)
  exact asIso (moduleBidualMap M)

/-- Interchanging tensor factors is compatible with every semilinear presheaf restriction. -/
private def presheafTensorCommIso {C : Type u} [Category C]
    (R : Cᵒᵖ ⥤ CommRingCat.{u})
    (M N : PresheafOfModules.{u} (R ⋙ forget₂ CommRingCat RingCat)) :
    PresheafOfModules.Monoidal.tensorObj (R := R) M N ≅
      PresheafOfModules.Monoidal.tensorObj (R := R) N M :=
  PresheafOfModules.isoMk
    (M₁ := PresheafOfModules.Monoidal.tensorObj (R := R) M N)
    (M₂ := PresheafOfModules.Monoidal.tensorObj (R := R) N M)
    (fun U => (TensorProduct.comm (R.obj U) (M.obj U) (N.obj U)).toModuleIso)
    (by
      intro U V i
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro m n
      change TensorProduct.comm (R.obj V) (M.obj V) (N.obj V)
        ((PresheafOfModules.Monoidal.tensorObj M N).map i (m ⊗ₜ n)) =
        (PresheafOfModules.Monoidal.tensorObj N M).map i (n ⊗ₜ m)
      rfl)

/-- The actual tensor-presheaf symmetry is the instance of the general semilinear construction. -/
private def tensorPresheafCommIso (M N : X.Modules) : tensorPresheaf M N ≅ tensorPresheaf N M :=
  presheafTensorCommIso X.presheaf M.val N.val

/-- The symmetry of actual sheaf tensor products is induced by the sectionwise tensor interchange. -/
def tensorModuleCommIso (M N : X.Modules) : tensorModule M N ≅ tensorModule N M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso (tensorPresheafCommIso M N)

/-- Finite locally free target duality identifies scalar bilinear maps with actual module-sheaf morphisms. -/
def moduleScalarHomEquiv (M N : X.Modules) (hN : IsFiniteLocallyFreeModule N) :
    (tensorModule (dualModule N) M ⟶ unitModule X) ≃ (M ⟶ N) :=
  ((tensorModuleCommIso M (dualModule N)).homFromEquiv.symm.trans
    (homModuleHomEquiv (dualModule N) (unitModule X) M)).trans
      (moduleBidualIso N hN).symm.homToEquiv

/-- Forgetting the identity algebra gives the original structure module, with the same section functions. -/
private def unitAlgebraUnderlyingIso (T : Scheme.{u}) :
    algebraUnderlyingModule (Under.mk (𝟙 T.sheaf)) ≅ unitModule T where
  hom :=
    { val :=
      { app U := ModuleCat.ofHom
          (X := (algebraUnderlyingModule (Under.mk (𝟙 T.sheaf))).val.obj U)
          (Y := (unitModule T).val.obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality {U V} i := by ext; rfl } }
  inv :=
    { val :=
      { app U := ModuleCat.ofHom
          (X := (unitModule T).val.obj U)
          (Y := (algebraUnderlyingModule (Under.mk (𝟙 T.sheaf))).val.obj U)
          { toFun := fun x => x
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        naturality {U V} i := by ext; rfl } }
  hom_inv_id := by ext U x; rfl
  inv_hom_id := by ext U x; rfl

/-- The actual relative spectrum of the symmetric algebra represents scalar maps from the original module sheaf. -/
def moduleScalarSpace (E : X.Modules) (qc : IsQuasiCoherentModule E) : Over X :=
  Over.mk (SymmetricAlgebraSheaf.quasiCoherentAlgebra E qc).projection

/-- The underlying module of the actual direct-image structure algebra is the direct image of the structure module. -/
private def directImageUnderlyingUnitIso {T : Scheme.{u}} (g : T ⟶ X) :
    algebraUnderlyingModule (directImageStructure g) ≅
      (Scheme.Modules.pushforward g).obj (unitModule T) :=
  (algebraUnderlyingFunctor X).mapIso (pushforwardAlgebraUnitIso g).symm ≪≫
    underlyingDirectImageIso g (Under.mk (𝟙 T.sheaf)) ≪≫
      (Scheme.Modules.pushforward g).mapIso (unitAlgebraUnderlyingIso T)

/-- In its adjoint formulation, a point of the symmetric spectrum is a map to the actual direct-image structure module. -/
def moduleScalarSpaceAdjointEquiv (E : X.Modules) (qc : IsQuasiCoherentModule E)
    {T : Scheme.{u}} (g : T ⟶ X) :
    (Over.mk g ⟶ moduleScalarSpace E qc) ≃
      (E ⟶ (Scheme.Modules.pushforward g).obj (unitModule T)) :=
  (((SymmetricAlgebraSheaf.quasiCoherentAlgebra E qc).homEquivDirectImage.trans
    (SymmetricAlgebraSheaf.quasiCoherentAlgebra E qc).directImageMapsEquivSheaves).trans
    ((SymmetricAlgebraSheaf.algebraSheafIso E qc).homFromEquiv.trans
      (SymmetricAlgebraSheaf.homEquiv E (directImageStructure g)))).trans
      (directImageUnderlyingUnitIso g).homToEquiv

/-- On every test scheme, the symmetric relative spectrum represents actual scalar-valued module maps. -/
def moduleScalarSpaceHomEquiv (E : X.Modules) (qc : IsQuasiCoherentModule E)
    {T : Scheme.{u}} (g : T ⟶ X) :
    (Over.mk g ⟶ moduleScalarSpace E qc) ≃
      ((Scheme.Modules.pullback g).obj E ⟶ unitModule T) :=
  (moduleScalarSpaceAdjointEquiv E qc g).trans
    ((Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _).symm

/-- Change of test scheme acts on the actual structure functions in direct image. -/
def testStructureModuleMap {T T' : Scheme.{u}} {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) :
    (Scheme.Modules.pushforward g).obj (unitModule T) ⟶
      (Scheme.Modules.pushforward g').obj (unitModule T') :=
  (directImageUnderlyingUnitIso g).inv ≫
    (algebraUnderlyingFunctor X).map (directImageStructureMap t) ≫
      (directImageUnderlyingUnitIso g').hom

/-- The scalar-space representation is natural on all test schemes, expressed by actual adjoint module maps. -/
theorem moduleScalarSpaceAdjointEquiv_precomp (E : X.Modules) (qc : IsQuasiCoherentModule E)
    {T T' : Scheme.{u}} {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) (a : Over.mk g ⟶ moduleScalarSpace E qc) :
    moduleScalarSpaceAdjointEquiv E qc g' (t ≫ a) =
      moduleScalarSpaceAdjointEquiv E qc g a ≫ testStructureModuleMap t := by
  let Q := SymmetricAlgebraSheaf.quasiCoherentAlgebra E qc
  let e := SymmetricAlgebraSheaf.algebraSheafIso E qc
  let c := (Q.homEquivDirectImage (g := g)).trans Q.directImageMapsEquivSheaves
  let c' := (Q.homEquivDirectImage (g := g')).trans Q.directImageMapsEquivSheaves
  change (SymmetricAlgebraSheaf.homEquiv E (directImageStructure g'))
      (e.inv ≫ c' (t ≫ a)) ≫ _ =
    ((SymmetricAlgebraSheaf.homEquiv E (directImageStructure g))
      (e.inv ≫ c a) ≫ _) ≫ _
  rw [show c' (t ≫ a) = c a ≫ directImageStructureMap t from
    Q.homEquivSheaves_precomp t a, ← Category.assoc]
  have nat := (SymmetricAlgebraSheaf.adjunction X).homEquiv_naturality_right
    (e.inv ≫ c a) (directImageStructureMap t)
  change (SymmetricAlgebraSheaf.homEquiv E (directImageStructure g'))
      ((e.inv ≫ c a) ≫ directImageStructureMap t) =
    (SymmetricAlgebraSheaf.homEquiv E (directImageStructure g))
      (e.inv ≫ c a) ≫ (algebraUnderlyingFunctor X).map (directImageStructureMap t) at nat
  rw [nat]
  simp only [testStructureModuleMap, Category.assoc, Iso.hom_inv_id_assoc]
/-- Maps out of a sheaf coproduct are the actual component morphisms. -/
private def moduleCoproductHomEquiv {I : Type u} (E : I → X.Modules) (N : X.Modules) :
    (∐ E ⟶ N) ≃ (∀ i, E i ⟶ N) where
  toFun f i := Sigma.ι E i ≫ f
  invFun f := Sigma.desc f
  left_inv f := by apply Sigma.hom_ext; intro i; simp
  right_inv f := by funext i; simp

/-- The coefficient sheaf of the family of actual module-sheaf morphisms. -/
def moduleHomCoefficientSheaf {I : Type u} (M N : I → X.Modules) : X.Modules :=
  ∐ (fun i => tensorModule (dualModule (N i)) (M i))

/-- The Hom coefficient sheaf is quasi-coherent for any small family of finite locally free sheaves. -/
theorem moduleHomCoefficientSheaf_quasiCoherent {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i)) :
    IsQuasiCoherentModule (moduleHomCoefficientSheaf M N) :=
  coproduct_quasiCoherent _ (fun i => tensorModule_isQuasiCoherent
    (dualModule_isFiniteLocallyFree (N i) (hN i)).quasiCoherent (hM i).quasiCoherent)

/-- The actual Hom bundle is the symmetric relative spectrum of its scalar coefficient sheaf. -/
def moduleHomBundle {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i)) : Over X :=
  moduleScalarSpace (moduleHomCoefficientSheaf M N) (moduleHomCoefficientSheaf_quasiCoherent M N hM hN)

/-- Arbitrary test-scheme points of the actual Hom bundle are exactly the actual pulled-back module maps. -/
def moduleHomBundleHomEquiv {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    {T : Scheme.{u}} (g : T ⟶ X) :
    (Over.mk g ⟶ moduleHomBundle M N hM hN) ≃
      (∀ i, (Scheme.Modules.pullback g).obj (M i) ⟶ (Scheme.Modules.pullback g).obj (N i)) := by
  let F := Scheme.Modules.pullback g
  let C := fun i => tensorModule (dualModule (N i)) (M i)
  let d := fun i => dualModulePullbackIso g (N i) (hN i)
  let t := fun i => quasiCoherentPullbackTensorIso g
    (dualModule_isFiniteLocallyFree (N i) (hN i)).quasiCoherent (hM i).quasiCoherent ≪≫
      tensorModuleIso (d i) (Iso.refl (F.obj (M i)))
  exact (moduleScalarSpaceHomEquiv (moduleHomCoefficientSheaf M N)
      (moduleHomCoefficientSheaf_quasiCoherent M N hM hN) g).trans
    ((PreservesCoproduct.iso F C).homFromEquiv.trans
      ((moduleCoproductHomEquiv (fun i => F.obj (C i)) (unitModule T)).trans
        (Equiv.piCongrRight (fun i => ((t i).homFromEquiv.trans
          (moduleScalarHomEquiv (F.obj (M i)) (F.obj (N i)) ((hN i).pullback (f := g))))))))

/-- Uncurrying evaluates a local dual section on its actual argument. -/
private theorem uncurryDual_tmul (M P : X.Modules) (b : P ⟶ dualModule M)
    (U : X.Opensᵒᵖ) (a : P.val.obj U) (m : M.val.obj U) :
    (tensorModuleHomEquiv P M (unitModule X)
      ((homModuleHomEquiv M (unitModule X) P).symm b)).app U
        (a ⊗ₜ[X.presheaf.obj U] m) =
      moduleHomEval M (unitModule X) U.unop (b.val.app U a) m := by
  change ((tensorModuleHomEquiv P M (unitModule X))
    ((tensorModuleHomEquiv P M (unitModule X)).symm
      ((moduleHomPresheafHomEquiv M (unitModule X) P).symm b.val))).app U
        (a ⊗ₜ[X.presheaf.obj U] m) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The inverse scalar-Hom correspondence is the actual coefficient-evaluation residual map. -/
theorem moduleScalarHomEquiv_symm_apply (M N : X.Modules) (hN : IsFiniteLocallyFreeModule N)
    (f : M ⟶ N) : (moduleScalarHomEquiv M N hN).symm f = moduleMapScalarResidual f := by
  apply tensorModule_hom_ext
  change (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).homEquiv _ _
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        (tensorPresheafCommIso M (dualModule N)).inv ≫
          (homModuleHomEquiv (dualModule N) (unitModule X) M).symm
            (f ≫ (moduleBidualIso N hN).hom)) = _
  rw [Adjunction.homEquiv_naturality_left]
  change _ = tensorModuleHomEquiv _ _ _
    (tensorModuleMap (𝟙 (dualModule N)) f ≫ moduleDualEvaluation N)
  rw [tensorModuleHomEquiv_map_comp]
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a m
  change (tensorModuleHomEquiv M (dualModule N) (unitModule X)
      ((homModuleHomEquiv (dualModule N) (unitModule X) M).symm
        (f ≫ (moduleBidualIso N hN).hom))).app U (m ⊗ₜ a) =
    (tensorModuleHomEquiv (dualModule N) N (unitModule X)
      ((homModuleHomEquiv N (unitModule X) (dualModule N)).symm (𝟙 _))).app U
        (a ⊗ₜ (f.val.app U m))
  exact (uncurryDual_tmul (dualModule N) M (f ≫ (moduleBidualIso N hN).hom) U m a).trans
    ((moduleBidualMap_eval N U.unop (f.val.app U m) a).trans
      (uncurryDual_tmul N (dualModule N) (𝟙 _) U a (f.val.app U m)).symm)

/-- The affine chart of any relative spectrum is its actual slice pullback. -/
private def relativeSpecAffineChartIso (Q : QuasiCoherentAlgebra X) (U : X.AffineZariskiSite) :
    (Over.pullback U.1.ι).obj (Over.mk Q.projection) ≅
      Over.mk (Spec.map (Q.algebra.app (op U)) ≫ U.2.isoSpec.inv) :=
  Over.isoMk (Q.isPullback_chart U).flip.isoPullback.symm
    (Q.isPullback_chart U).flip.isoPullback_inv_snd

/-- Transporting an affine algebra spectrum along a ring isomorphism preserves its structure map. -/
private def spectrumAlgebraIso {R A B : CommRingCat.{u}} (a : R ⟶ A) (b : R ⟶ B)
    (e : A ≅ B) (he : b ≫ e.inv = a) :
    Over.mk (Spec.map a) ≅ Over.mk (Spec.map b) := by
  refine Over.isoMk (Scheme.Spec.mapIso e.op).symm ?_
  change Spec.map e.inv ≫ Spec.map b = Spec.map a
  rw [← Spec.map_comp, he]

/-- A basis of a coefficient module identifies its symmetric spectrum with affine space over any chosen affine base. -/
private def symmetricSpectrumBasisIso {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    {T : Scheme.{u}} (eBase : T ≅ Spec R) {J : Type} (b : Module.Basis J R M) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M))) ≫ eBase.inv) ≅
      Over.mk ((AffineSpace J T) ↘ T) := by
  let poly := SymmetricAlgebra.equivMvPolynomial b
  let eRing := poly.toRingEquiv.toCommRingCatIso
  have ring : CommRingCat.ofHom MvPolynomial.C ≫ eRing.inv =
      CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)) := by
    apply CommRingCat.hom_ext
    ext r
    exact poly.symm.commutes r
  let e₀ := spectrumAlgebraIso (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M)))
    (CommRingCat.ofHom MvPolynomial.C) eRing ring
  let e₁ : Over.mk (Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ eBase.inv) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R (SymmetricAlgebra R M))) ≫ eBase.inv) :=
    (Over.map eBase.inv).mapIso e₀.symm
  let e₂ := AffineSpace.SpecIso J R
  let e₃ := (AffineSpace.functor.obj (op J)).mapIso eBase
  let e : Spec (CommRingCat.of (MvPolynomial J R)) ≅ AffineSpace J T := e₂.symm ≪≫ e₃.symm
  refine e₁.symm ≪≫ Over.isoMk e ?_
  change (e₂.inv ≫ AffineSpace.map J eBase.inv) ≫ (AffineSpace J T ↘ T) = _
  rw [Category.assoc, AffineSpace.map_over]
  rw [← Category.assoc]
  exact congrArg (fun z => z ≫ eBase.inv) (AffineSpace.SpecIso_inv_over (n := J) R)

/-- A coefficient basis identifies the relative spectrum over an affine chart with the corresponding affine space. -/
def moduleScalarSpaceAffineBasisIso (E : X.Modules) (qc : IsQuasiCoherentModule E)
    (U : X.affineOpens) {J : Type} (b : Module.Basis J Γ(X, U.1) (E.val.obj (op U.1))) :
    (Over.pullback U.1.ι).obj (moduleScalarSpace E qc) ≅
      Over.mk ((AffineSpace J U.1.toScheme) ↘ U.1.toScheme) :=
  relativeSpecAffineChartIso (SymmetricAlgebraSheaf.quasiCoherentAlgebra E qc) ⟨U.1, U.property⟩ ≪≫
    symmetricSpectrumBasisIso (E.val.obj (op U.1)) U.property.isoSpec b

/-- Tensor products of finite locally free actual module sheaves remain finite locally free. -/
theorem tensorModule_finiteLocallyFree {M N : X.Modules}
    (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) :
    IsFiniteLocallyFreeModule (tensorModule M N) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  obtain ⟨A, hA, ⟨eA⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM U
  obtain ⟨B, hB, ⟨eB⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hN U
  letI := hA.finitePresentation
  letI := hA.projective
  letI := hB.finitePresentation
  letI := hB.projective
  have finite : Module.Finite Γ(X, U.1) (A ⊗ B : ModuleCat Γ(X, U.1)) := by
    change Module.Finite Γ(X, U.1) (A ⊗[Γ(X, U.1)] B)
    infer_instance
  have projective : Module.Projective Γ(X, U.1) (A ⊗ B : ModuleCat Γ(X, U.1)) := by
    change Module.Projective Γ(X, U.1) (A ⊗[Γ(X, U.1)] B)
    infer_instance
  refine ⟨A ⊗ B, CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨finite, projective⟩, ⟨?_⟩⟩
  exact ((tildeTensorIso Γ(X, U.1)).app (A, B)).symm ≪≫ tensorModuleIso eA eB ≪≫
    (restrictTensorModuleIso U.property.fromSpec M N).symm

/-- Finite coproducts of actual finite locally free sheaves remain finite locally free. -/
theorem coproduct_finiteLocallyFree {I : Type u} [Finite I] (M : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) : IsFiniteLocallyFreeModule (∐ M) := by
  classical
  letI := Fintype.ofFinite I
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  choose A hA eA using fun i => isFiniteLocallyFreeModule_iff_on_affineOpens.mp (hM i) U
  let e := fun i => Classical.choice (eA i)
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let T := tilde.functor Γ(X, U.1)
  letI : ∀ i, Module.FinitePresentation Γ(X, U.1) (A i) := fun i => (hA i).finitePresentation
  letI : ∀ i, Module.Projective Γ(X, U.1) (A i) := fun i => (hA i).projective
  let coeff := ModuleCat.coprodIsoDirectSum A
  letI : Module.Finite Γ(X, U.1) (DirectSum I (fun i => A i)) :=
    Module.Finite.equiv (DFinsupp.linearEquivFunOnFintype).symm
  letI : Module.Projective Γ(X, U.1) (DirectSum I (fun i => A i)) := by
    change Module.Projective Γ(X, U.1) (Π₀ i, A i)
    infer_instance
  have finite : Module.Finite Γ(X, U.1) (∐ A : ModuleCat Γ(X, U.1)) :=
    Module.Finite.equiv coeff.toLinearEquiv.symm
  have projective : Module.Projective Γ(X, U.1) (∐ A : ModuleCat Γ(X, U.1)) :=
    Module.Projective.of_equiv coeff.toLinearEquiv.symm
  refine ⟨∐ A, CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr
    ⟨finite, projective⟩, ⟨?_⟩⟩
  exact PreservesCoproduct.iso T A ≪≫ Sigma.mapIso e ≪≫ (PreservesCoproduct.iso F M).symm

/-- Finite families have finite locally free Hom coefficient sheaves. -/
theorem moduleHomCoefficientSheaf_finiteLocallyFree {I : Type u} [Finite I]
    (M N : I → X.Modules) (hM : ∀ i, IsFiniteLocallyFreeModule (M i))
    (hN : ∀ i, IsFiniteLocallyFreeModule (N i)) :
    IsFiniteLocallyFreeModule (moduleHomCoefficientSheaf M N) :=
  coproduct_finiteLocallyFree _ (fun i => tensorModule_finiteLocallyFree
    (dualModule_isFiniteLocallyFree (N i) (hN i)) (hM i))

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Freeness over the standard localized ring transfers to any actual localized module. -/
private theorem free_of_standardLocalization {R A M P : Type u} [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    [Module A P] [IsScalarTower R A P] (S : Submonoid R) [IsLocalization S A]
    (f : M →ₗ[R] P) [IsLocalizedModule S f]
    [Module.Free (Localization S) (LocalizedModule S M)] : Module.Free A P := by
  let e := (IsLocalization.algEquiv S (Localization S) A).toRingEquiv
  apply Module.Free.of_ringEquiv (M := LocalizedModule S M) (M' := P) e
  refine { __ := IsLocalizedModule.iso S f, map_smul' := ?_ }
  intro r x
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq S r
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f s)).1
  simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, LinearEquiv.coe_coe,
    Module.algebraMap_end_apply, AlgEquiv.toRingEquiv_eq_coe,
    AlgEquiv.toRingEquiv_toRingHom, RingHom.coe_coe, IsLocalization.algEquiv_apply,
    IsLocalization.map_id_mk', e]
  simp only [← map_smul, ← smul_assoc, IsLocalization.smul_mk'_self, algebraMap_smul]

/-- Every finite locally free actual sheaf has a finite coefficient basis on an affine neighborhood of each point. -/
theorem exists_affineCoefficientBasis (E : X.Modules) (hE : IsFiniteLocallyFreeModule E) (x : X) :
    ∃ (U : X.affineOpens) (m : ℕ), x ∈ U.1 ∧
      Nonempty (Module.Basis (Fin m) Γ(X, U.1) (E.val.obj (op U.1))) := by
  classical
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : X.affineOpens := ⟨V, hV⟩
  obtain ⟨cover, spans, localFree⟩ := affineSections_finiteProjective E hE W
  let p := hV.primeIdealOf ⟨x, hxV⟩
  have existsr : ∃ r : cover, r.val ∉ p.asIdeal := by
    by_contra! hall
    have le : Ideal.span (cover : Set Γ(X, V)) ≤ p.asIdeal :=
      Ideal.span_le.mpr (fun r hr => hall ⟨r, hr⟩)
    rw [spans] at le
    exact p.isPrime.ne_top (top_le_iff.mp le)
  obtain ⟨r, hr⟩ := existsr
  let U := X.affineBasicOpen r.val
  have hxU : x ∈ U.1 := by
    have mem : hV.fromSpec p ∈ U.1 :=
      (hV.fromSpec_image_basicOpen r.val).le ⟨p, hr, rfl⟩
    have eq : hV.fromSpec p = x := hV.fromSpec_primeIdealOf ⟨x, hxV⟩
    exact eq ▸ mem
  let a : Γ(X, V) ⟶ Γ(X, U.1) := X.presheaf.map (homOfLE (X.basicOpen_le r.val)).op
  letI : Algebra Γ(X, V) Γ(X, U.1) := a.hom.toAlgebra
  letI : Module Γ(X, V) (E.val.obj (op U.1)) := Module.compHom _ a.hom
  letI : IsScalarTower Γ(X, V) Γ(X, U.1) (E.val.obj (op U.1)) :=
    .of_algebraMap_smul (fun _ _ => rfl)
  letI : IsLocalization.Away r.val Γ(X, U.1) := hV.isLocalization_basicOpen r.val
  letI := affineSections_localize hV E (hE.quasiCoherent W) r.val
  letI := (localFree r).1
  letI : Module.Free Γ(X, U.1) (E.val.obj (op U.1)) :=
    free_of_standardLocalization (Submonoid.powers r.val)
      (E.val.map (homOfLE (X.basicOpen_le r.val)).op).hom
  letI := (affineSections_finiteProjective E hE U).finitePresentation
  letI : Nontrivial Γ(X, U.1) := nontrivial_of_ne (0 : Γ(X, U.1)) 1 (by
    intro hz
    apply (U.property.primeIdealOf ⟨x, hxU⟩).isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← hz]
    exact Ideal.zero_mem _)
  let b := Module.Free.chooseBasis Γ(X, U.1) (E.val.obj (op U.1))
  letI := Module.Finite.finite_basis b
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex Γ(X, U.1) (E.val.obj (op U.1)))
  exact ⟨U, Fintype.card _, hxU, ⟨b.reindex (Fintype.equivFin _)⟩⟩

/-- The symmetric scalar space of a finite locally free sheaf is locally a finite-dimensional affine space. -/
theorem moduleScalarSpace_locallyTrivial (E : X.Modules) (hE : IsFiniteLocallyFreeModule E) :
    ∀ x : X, ∃ (U : X.affineOpens) (m : ℕ), x ∈ U.1 ∧
      Nonempty ((Over.pullback U.1.ι).obj (moduleScalarSpace E hE.quasiCoherent) ≅
        Over.mk ((AffineSpace (Fin m) U.1.toScheme) ↘ U.1.toScheme)) := by
  intro x
  obtain ⟨U, m, hx, ⟨b⟩⟩ := exists_affineCoefficientBasis E hE x
  exact ⟨U, m, hx, ⟨moduleScalarSpaceAffineBasisIso E hE.quasiCoherent U b⟩⟩

/-- Finite families of finite locally free modules have an actual Hom bundle with local affine-space charts. -/
theorem moduleHomBundle_locallyTrivial {I : Type u} [Finite I] (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i)) :
    ∀ x : X, ∃ (U : X.affineOpens) (m : ℕ), x ∈ U.1 ∧
      Nonempty ((Over.pullback U.1.ι).obj (moduleHomBundle M N hM hN) ≅
        Over.mk ((AffineSpace (Fin m) U.1.toScheme) ↘ U.1.toScheme)) :=
  moduleScalarSpace_locallyTrivial _ (moduleHomCoefficientSheaf_finiteLocallyFree M N hM hN)

/-- Tensor products multiply the actual prescribed ranks of finite locally free sheaves. -/
theorem tensorModule_finiteLocallyFreeOfRank {M N : X.Modules} {m n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M m) (hN : IsFiniteLocallyFreeOfRank N n) :
    IsFiniteLocallyFreeOfRank (tensorModule M N) (m * n) := by
  refine ⟨tensorModule_finiteLocallyFree hM.1 hN.1, fun U => ?_⟩
  obtain ⟨A, hA, ⟨eA⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM.1 U
  obtain ⟨B, hB, ⟨eB⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hN.1 U
  letI := hA.finitePresentation
  letI := hA.flat
  letI := hB.finitePresentation
  letI := hB.flat
  refine ⟨A ⊗ B, ⟨((tildeTensorIso Γ(X, U.1)).app (A, B)).symm ≪≫
    tensorModuleIso eA eB ≪≫ (restrictTensorModuleIso U.property.fromSpec M N).symm⟩, ?_⟩
  intro p
  change Module.rankAtStalk (A ⊗[Γ(X, U.1)] B) p = m * n
  rw [Module.rankAtStalk_tensorProduct]
  exact congrArg₂ (· * ·) ((hM.2 U).rank A eA p) ((hN.2 U).rank B eB p)

/-- Finite coproducts add actual prescribed ranks of finite locally free sheaves. -/
theorem coproduct_finiteLocallyFreeOfRank {I : Type u} [Fintype I] (M : I → X.Modules)
    (n : I → ℕ) (hM : ∀ i, IsFiniteLocallyFreeOfRank (M i) (n i)) :
    IsFiniteLocallyFreeOfRank (∐ M) (∑ i, n i) := by
  classical
  refine ⟨coproduct_finiteLocallyFree M (fun i => (hM i).1), fun U => ?_⟩
  choose A hA eA using fun i => isFiniteLocallyFreeModule_iff_on_affineOpens.mp (hM i).1 U
  let e := fun i => Classical.choice (eA i)
  let F := Scheme.Modules.restrictFunctor U.property.fromSpec
  let T := tilde.functor Γ(X, U.1)
  letI : ∀ i, Module.FinitePresentation Γ(X, U.1) (A i) := fun i => (hA i).finitePresentation
  letI : ∀ i, Module.Flat Γ(X, U.1) (A i) := fun i => (hA i).flat
  let coeff : (∐ A : ModuleCat Γ(X, U.1)) ≅ ModuleCat.of Γ(X, U.1) (∀ i, A i) :=
    ModuleCat.coprodIsoDirectSum A ≪≫ (DirectSum.linearEquivFunOnFintype Γ(X, U.1) I (fun i => A i)).toModuleIso
  refine ⟨∐ A, ⟨PreservesCoproduct.iso T A ≪≫ Sigma.mapIso e ≪≫
    (PreservesCoproduct.iso F M).symm⟩, ?_⟩
  intro p
  rw [congrFun (Module.rankAtStalk_eq_of_equiv coeff.toLinearEquiv) p,
    Module.rankAtStalk_pi, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl (fun i _ => (hM i).2 U |>.rank (A i) (e i) p)

/-- The scalar coefficient sheaf of a finite Hom family has the expected rank. -/
theorem moduleHomCoefficientSheaf_finiteLocallyFreeOfRank {I : Type u} [Fintype I]
    (M N : I → X.Modules) (m n : I → ℕ)
    (hM : ∀ i, IsFiniteLocallyFreeOfRank (M i) (m i))
    (hN : ∀ i, IsFiniteLocallyFreeOfRank (N i) (n i)) :
    IsFiniteLocallyFreeOfRank (moduleHomCoefficientSheaf M N) (∑ i, m i * n i) := by
  have h := coproduct_finiteLocallyFreeOfRank
    (fun i => tensorModule (dualModule (N i)) (M i)) (fun i => n i * m i)
    (fun i => tensorModule_finiteLocallyFreeOfRank
      (dualModule_finiteLocallyFreeOfRank (N i) (n i) (hN i)) (hM i))
  simpa only [Nat.mul_comm] using h

/-- Prescribed sheaf rank can be read in its actual affine coefficient sections. -/
private theorem affineCoefficient_rank (E : X.Modules) {n : ℕ}
    (hE : IsFiniteLocallyFreeOfRank E n) (U : X.affineOpens) (p : PrimeSpectrum Γ(X, U.1)) :
    Module.rankAtStalk (E.val.obj (op U.1)) p = n := by
  obtain ⟨A, ⟨e⟩, rank⟩ := hE.2 U
  let a := affinePresentationSectionsIso U.property E A e
  exact (congrFun (Module.rankAtStalk_eq_of_equiv a.toLinearEquiv) p).symm.trans (rank p)

/-- Prescribed-rank locally free sheaves have affine coefficient bases of exactly that rank near every point. -/
theorem exists_affineCoefficientBasis_of_rank (E : X.Modules) (n : ℕ)
    (hE : IsFiniteLocallyFreeOfRank E n) (x : X) :
    ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty (Module.Basis (Fin n) Γ(X, U.1) (E.val.obj (op U.1))) := by
  obtain ⟨U, m, hx, ⟨b⟩⟩ := exists_affineCoefficientBasis E hE.1 x
  letI : Nontrivial Γ(X, U.1) := nontrivial_of_ne (0 : Γ(X, U.1)) 1 (by
    intro hz
    apply (U.property.primeIdealOf ⟨x, hx⟩).isPrime.ne_top
    apply (Ideal.eq_top_iff_one _).mpr
    rw [← hz]
    exact Ideal.zero_mem _)
  letI := Module.Free.of_basis b
  have rank : m = n := by
    have equal := affineCoefficient_rank E hE U (U.property.primeIdealOf ⟨x, hx⟩)
    rw [Module.rankAtStalk_eq_finrank_of_free] at equal
    have card : m = Module.finrank Γ(X, U.1) (E.val.obj (op U.1)) := by
      simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm
    exact card.trans equal
  subst m
  exact ⟨U, hx, ⟨b⟩⟩

/-- The actual Hom bundle of fixed-rank carriers is locally the affine space of the expected total Hom rank. -/
theorem moduleHomBundle_locallyTrivial_of_rank {I : Type u} [Fintype I]
    (M N : I → X.Modules) (m n : I → ℕ)
    (hM : ∀ i, IsFiniteLocallyFreeOfRank (M i) (m i))
    (hN : ∀ i, IsFiniteLocallyFreeOfRank (N i) (n i)) :
    ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧
      Nonempty ((Over.pullback U.1.ι).obj
        (moduleHomBundle M N (fun i => (hM i).1) (fun i => (hN i).1)) ≅
        Over.mk ((AffineSpace (Fin (∑ i, m i * n i)) U.1.toScheme) ↘ U.1.toScheme)) := by
  intro x
  obtain ⟨U, hx, ⟨b⟩⟩ := exists_affineCoefficientBasis_of_rank _ _
    (moduleHomCoefficientSheaf_finiteLocallyFreeOfRank M N m n hM hN) x
  exact ⟨U, hx, ⟨moduleScalarSpaceAffineBasisIso _ _ U b⟩⟩

/-- Pulling back a scalar module map uses the canonical module composition and unit constraints. -/
def scalarMapPullback {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T)
    (E : X.Modules) (a : (Scheme.Modules.pullback g).obj E ⟶ unitModule T) :
    (Scheme.Modules.pullback (f ≫ g)).obj E ⟶ unitModule T' :=
  (Scheme.Modules.pullbackComp f g).inv.app E ≫ (Scheme.Modules.pullback f).map a ≫
    (RealizationFamilies.unitModulePullbackIso f).hom

/-- Adjoint scalar maps commute with arbitrary actual test-scheme pullback. -/
private theorem scalarMapPullback_adjoint {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T)
    (E : X.Modules) (a : (Scheme.Modules.pullback g).obj E ⟶ unitModule T) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
      (scalarMapPullback g f E a) =
    (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _ a ≫
      testStructureModuleMap (Over.homMk f : Over.mk (f ≫ g) ⟶ Over.mk g) := by
  let c := (Scheme.Modules.pullback f).map a ≫
    (RealizationFamilies.unitModulePullbackIso f).hom
  change (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _
    ((Scheme.Modules.pullbackComp f g).inv.app E ≫ c) = _
  conv_lhs =>
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      pullbackComp_inv_unit, Category.assoc,
      ← (Scheme.Modules.pushforwardComp f g).hom.naturality, ← Category.assoc]
  change ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
    (Scheme.Modules.pullbackPushforwardAdjunction f)).homEquiv _ _ c ≫
    (Scheme.Modules.pushforwardComp f g).hom.app (unitModule T') = _
  rw [Adjunction.comp_homEquiv]
  change (Scheme.Modules.pullbackPushforwardAdjunction g).homEquiv _ _
    ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullback f).map a ≫ (RealizationFamilies.unitModulePullbackIso f).hom)) ≫ _ = _
  rw [Adjunction.homEquiv_naturality_left, RealizationFamilies.unitModulePullbackIso_homEquiv,
    Adjunction.homEquiv_naturality_right, Category.assoc]
  congr 1
  ext U m
  change f.app (g ⁻¹ᵁ U) m = f.appLE (g ⁻¹ᵁ U) (f ⁻¹ᵁ (g ⁻¹ᵁ U)) le_rfl m
  rw [Scheme.Hom.appLE_eq_app]

/-- The all-test scalar-space equivalence is natural for actual module pullback along every scheme morphism. -/
theorem moduleScalarSpaceHomEquiv_precomp (E : X.Modules) (qc : IsQuasiCoherentModule E)
    {T T' : Scheme.{u}} (g : T ⟶ X) (f : T' ⟶ T)
    (a : Over.mk g ⟶ moduleScalarSpace E qc) :
    moduleScalarSpaceHomEquiv E qc (f ≫ g) ((Over.homMk f : Over.mk (f ≫ g) ⟶ Over.mk g) ≫ a) =
      scalarMapPullback g f E (moduleScalarSpaceHomEquiv E qc g a) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).homEquiv _ _).injective
  rw [scalarMapPullback_adjoint]
  simp only [moduleScalarSpaceHomEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact moduleScalarSpaceAdjointEquiv_precomp E qc (Over.homMk f) a

end

end SHIGURE.MinimalScheme
