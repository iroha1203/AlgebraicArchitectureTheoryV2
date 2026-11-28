import Formal.SHIGURE.Part2.MinimalScheme.HomBundle

/-!
# Naturality of the actual Hom-bundle representation

The scalar-spectrum representation and the canonical tensor, dual, and
module pullback constraints identify precomposition of test morphisms
with pullback of the represented actual module maps.

## Implementation notes

Evaluation determines the dual comparison, so its composition equation
is proved from the existing tensor and unit composition equations.
No comparison or naturality certificate is an input.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent

noncomputable section

universe u

variable {X T T' : Scheme.{u}}

/-- Inverting the two initial isomorphisms in a commutative composition equation. -/
private theorem inverse_composite_eq {C : Type*} [Category C]
    {A B C' D E : C} (a : A ⟶ B) (b : B ⟶ C') (c : C' ⟶ D)
    (d : A ⟶ E) (e : E ⟶ D) [IsIso a] [IsIso b] [IsIso e]
    (h : a ≫ b ≫ c = d ≫ e) : inv b ≫ inv a ≫ d = c ≫ inv e := by
  apply (cancel_mono e).mp
  rw [Category.assoc, Category.assoc, ← h]
  simp only [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The inverse tensor comparisons respect composition of actual scheme pullbacks. -/
@[reassoc] private theorem pullbackTensor_inv_comp (g : T ⟶ X) (f : T' ⟶ T)
    (M N : X.Modules) (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) :
    (quasiCoherentPullbackTensorIso f (hM.pullback (f := g)) (hN.pullback (f := g))).inv ≫
      (Scheme.Modules.pullback f).map (quasiCoherentPullbackTensorIso g hM hN).inv ≫
        (Scheme.Modules.pullbackComp f g).hom.app (tensorModule M N) =
      tensorModuleMap ((Scheme.Modules.pullbackComp f g).hom.app M)
        ((Scheme.Modules.pullbackComp f g).hom.app N) ≫
          (quasiCoherentPullbackTensorIso (f ≫ g) hM hN).inv := by
  let a := (Scheme.Modules.pullback f).map (quasiCoherentPullbackTensorIso g hM hN).hom
  let b := (quasiCoherentPullbackTensorIso f (hM.pullback (f := g)) (hN.pullback (f := g))).hom
  let c := tensorModuleMap ((Scheme.Modules.pullbackComp f g).hom.app M)
    ((Scheme.Modules.pullbackComp f g).hom.app N)
  let d := (Scheme.Modules.pullbackComp f g).hom.app (tensorModule M N)
  let e := (quasiCoherentPullbackTensorIso (f ≫ g) hM hN).hom
  have eq : a ≫ b ≫ c = d ≫ e := pullbackTensorMap_comp g f M N
  have result := inverse_composite_eq a b c d e eq
  simpa only [a, b, c, d, e, ← Functor.map_inv] using result

/-- Uncurrying a local-dual-valued map is its actual composite with the evaluation pairing. -/
private theorem uncurryDual_eq (M P : X.Modules) (a : P ⟶ dualModule M) :
    (homModuleHomEquiv M (unitModule X) P).symm a =
      tensorModuleMap a (𝟙 M) ≫ moduleDualEvaluation M := by
  apply (homModuleHomEquiv M (unitModule X) P).injective
  rw [Equiv.apply_symm_apply, homModuleHomEquiv_precomp]
  simp only [moduleDualEvaluation, Equiv.apply_symm_apply, Category.comp_id]

/-- The actual tensor comparison is natural in its first input, in inverse-comparison form. -/
@[reassoc] private theorem tensorPullback_inv_naturality (f : T ⟶ X)
    {A B C : X.Modules} (a : A ⟶ B)
    (hA : IsQuasiCoherentModule A) (hB : IsQuasiCoherentModule B)
    (hC : IsQuasiCoherentModule C) :
    tensorModuleMap ((Scheme.Modules.pullback f).map a)
        (𝟙 ((Scheme.Modules.pullback f).obj C)) ≫
      (quasiCoherentPullbackTensorIso f hB hC).inv =
      (quasiCoherentPullbackTensorIso f hA hC).inv ≫
        (Scheme.Modules.pullback f).map (tensorModuleMap a (𝟙 C)) := by
  apply (cancel_mono (quasiCoherentPullbackTensorIso f hB hC).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change _ = (quasiCoherentPullbackTensorIso f hA hC).inv ≫
    (Scheme.Modules.pullback f).map (tensorModuleMap a (𝟙 C)) ≫ pullbackTensorMap f B C
  rw [pullbackTensorMap_naturality]
  change _ = (quasiCoherentPullbackTensorIso f hA hC).inv ≫
    (quasiCoherentPullbackTensorIso f hA hC).hom ≫ _
  simp only [Iso.inv_hom_id_assoc]
  rw [(Scheme.Modules.pullback f).map_id]

/-- Evaluation of the actual dual map is the scalar residual of the original map. -/
private theorem dualMap_evaluation' {M N : X.Modules} (a : M ⟶ N) :
    tensorModuleMap (dualMap a) (𝟙 M) ≫ moduleDualEvaluation M =
      moduleMapScalarResidual a := by
  rw [← uncurryDual_eq]
  exact (homModuleHomEquiv M (unitModule X) (dualModule N)).symm_apply_apply _

/-- Tensoring with an identity respects composition in the first factor. -/
private theorem tensorMap_comp_left {A B C D : X.Modules} (a : A ⟶ B) (b : B ⟶ C) :
    tensorModuleMap (a ≫ b) (𝟙 D) =
      tensorModuleMap a (𝟙 D) ≫ tensorModuleMap b (𝟙 D) := by
  rw [← tensorModuleMap_comp, Category.id_comp]

/-- Canonical dual pullback comparisons compose according to the actual module pullback constraint. -/
theorem dualModulePullbackIso_comp (g : T ⟶ X) (f : T' ⟶ T)
    (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) :
    (Scheme.Modules.pullbackComp f g).inv.app (dualModule M) ≫
      (Scheme.Modules.pullback f).map (dualModulePullbackIso g M hM).hom ≫
        (dualModulePullbackIso f ((Scheme.Modules.pullback g).obj M) hM.pullback).hom =
      (dualModulePullbackIso (f ≫ g) M hM).hom ≫
        dualMap ((Scheme.Modules.pullbackComp f g).hom.app M) := by
  let F := Scheme.Modules.pullback g
  let G := Scheme.Modules.pullback f
  let H := Scheme.Modules.pullback (f ≫ g)
  let c := Scheme.Modules.pullbackComp f g
  let d := dualModulePullbackIso g M hM
  let d' := dualModulePullbackIso f (F.obj M) hM.pullback
  let d'' := dualModulePullbackIso (f ≫ g) M hM
  let A := quasiCoherentPullbackTensorIso g
    (dualModule_isFiniteLocallyFree M hM).quasiCoherent hM.quasiCoherent
  let B := quasiCoherentPullbackTensorIso f
    ((dualModule_isFiniteLocallyFree M hM).quasiCoherent.pullback (f := g))
      (hM.quasiCoherent.pullback (f := g))
  let B' := quasiCoherentPullbackTensorIso f
    (dualModule_isFiniteLocallyFree (F.obj M) hM.pullback).quasiCoherent
      (hM.quasiCoherent.pullback (f := g))
  let C := quasiCoherentPullbackTensorIso (f ≫ g)
    (dualModule_isFiniteLocallyFree M hM).quasiCoherent hM.quasiCoherent
  apply (homModuleHomEquiv (G.obj (F.obj M)) (unitModule T')
    (H.obj (dualModule M))).symm.injective
  rw [uncurryDual_eq, uncurryDual_eq]
  simp only [tensorMap_comp_left, Category.assoc]
  rw [dualModulePullbackIso_evaluation f (F.obj M) hM.pullback]
  change tensorModuleMap (c.inv.app (dualModule M)) (𝟙 _) ≫
    tensorModuleMap (G.map d.hom) (𝟙 _) ≫
    B'.inv ≫ G.map (moduleDualEvaluation (F.obj M)) ≫
      (RealizationFamilies.unitModulePullbackIso f).hom = _
  rw [tensorPullback_inv_naturality_assoc f d.hom
    ((dualModule_isFiniteLocallyFree M hM).quasiCoherent.pullback (f := g))
    (dualModule_isFiniteLocallyFree (F.obj M) hM.pullback).quasiCoherent
    (hM.quasiCoherent.pullback (f := g))]
  rw [← G.map_comp_assoc, dualModulePullbackIso_evaluation g M hM, G.map_comp, G.map_comp]
  simp only [Category.assoc]
  rw [RealizationFamilies.unitModulePullbackIso_comp g f]
  have hn : G.map (F.map (moduleDualEvaluation M)) ≫ c.hom.app (unitModule X) =
      c.hom.app (tensorModule (dualModule M) M) ≫ H.map (moduleDualEvaluation M) :=
    c.hom.naturality (moduleDualEvaluation M)
  rw [reassoc_of% hn]
  rw [pullbackTensor_inv_comp_assoc g f (dualModule M) M
    (dualModule_isFiniteLocallyFree M hM).quasiCoherent hM.quasiCoherent]
  simp only [← Category.assoc, ← tensorModuleMap_comp, Category.comp_id, Category.id_comp]
  rw [Category.assoc, Category.assoc, ← dualModulePullbackIso_evaluation (f ≫ g) M hM]
  rw [← Category.assoc, ← tensorModuleMap_comp]
  change tensorModuleMap
      ((c.inv.app (dualModule M) ≫ c.hom.app (dualModule M)) ≫ d''.hom)
      (c.hom.app M ≫ 𝟙 (H.obj M)) ≫ moduleDualEvaluation (H.obj M) =
    tensorModuleMap (d''.hom ≫ dualMap (c.hom.app M)) (𝟙 (G.obj (F.obj M))) ≫
      moduleDualEvaluation (G.obj (F.obj M))
  simp only [c.inv_hom_id_app, Category.id_comp]
  rw [tensorMap_comp_left, Category.assoc, dualMap_evaluation']
  simp only [moduleMapScalarResidual, ← Category.assoc, ← tensorModuleMap_comp,
    Category.id_comp, Category.comp_id]
  exact congrArg (fun q => tensorModuleMap d''.hom q ≫ moduleDualEvaluation (H.obj M))
    (Category.comp_id (c.hom.app M))

/-- The coefficient of an actual Hom family commutes with actual pullback through the canonical tensor and finite-dual comparisons. -/
def moduleHomCoefficientPullbackIso (g : T ⟶ X) (M N : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) :
    (Scheme.Modules.pullback g).obj (tensorModule (dualModule N) M) ≅
      tensorModule (dualModule ((Scheme.Modules.pullback g).obj N)) ((Scheme.Modules.pullback g).obj M) :=
  quasiCoherentPullbackTensorIso g
    (dualModule_isFiniteLocallyFree N hN).quasiCoherent hM.quasiCoherent ≪≫
      tensorModuleIso (dualModulePullbackIso g N hN) (Iso.refl _)

/-- A component of the Hom-bundle point correspondence is its actual coefficient map under scalar duality. -/
theorem moduleHomBundleHomEquiv_apply {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    (g : T ⟶ X) (a : Over.mk g ⟶ moduleHomBundle M N hM hN) (i : I) :
    moduleHomBundleHomEquiv M N hM hN g a i =
      moduleScalarHomEquiv ((Scheme.Modules.pullback g).obj (M i)) ((Scheme.Modules.pullback g).obj (N i))
        (hN i).pullback
        ((moduleHomCoefficientPullbackIso g (M i) (N i) (hM i) (hN i)).inv ≫
          (Scheme.Modules.pullback g).map (Sigma.ι (fun i => tensorModule (dualModule (N i)) (M i)) i) ≫
            moduleScalarSpaceHomEquiv (moduleHomCoefficientSheaf M N)
              (moduleHomCoefficientSheaf_quasiCoherent M N hM hN) g a) := by
  let F := Scheme.Modules.pullback g
  let C := fun i => tensorModule (dualModule (N i)) (M i)
  let e := moduleHomCoefficientPullbackIso g (M i) (N i) (hM i) (hN i)
  let v := moduleScalarSpaceHomEquiv (moduleHomCoefficientSheaf M N)
    (moduleHomCoefficientSheaf_quasiCoherent M N hM hN) g a
  have raw : moduleHomBundleHomEquiv M N hM hN g a i =
      moduleScalarHomEquiv (F.obj (M i)) (F.obj (N i)) (hN i).pullback
        (e.inv ≫ (Sigma.ι (fun j => F.obj (C j)) i ≫
          ((PreservesCoproduct.iso F C).inv ≫ v))) := rfl
  rw [raw, PreservesCoproduct.inv_hom, ι_comp_sigmaComparison_assoc]

/-- The component scalar residual is precisely the represented pulled-back coefficient map. -/
theorem moduleHomBundleHomEquiv_residual {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    (g : T ⟶ X) (a : Over.mk g ⟶ moduleHomBundle M N hM hN) (i : I) :
    moduleMapScalarResidual (moduleHomBundleHomEquiv M N hM hN g a i) =
      (moduleHomCoefficientPullbackIso g (M i) (N i) (hM i) (hN i)).inv ≫
        (Scheme.Modules.pullback g).map (Sigma.ι (fun i => tensorModule (dualModule (N i)) (M i)) i) ≫
          moduleScalarSpaceHomEquiv (moduleHomCoefficientSheaf M N)
            (moduleHomCoefficientSheaf_quasiCoherent M N hM hN) g a := by
  rw [moduleHomBundleHomEquiv_apply, ← moduleScalarHomEquiv_symm_apply]
  exact Equiv.symm_apply_apply _ _

/-- Coefficient pullback comparisons compose with the actual module pullback constraint. -/
theorem moduleHomCoefficientPullbackIso_comp (g : T ⟶ X) (f : T' ⟶ T)
    (M N : X.Modules) (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) :
    (Scheme.Modules.pullbackComp f g).inv.app (tensorModule (dualModule N) M) ≫
      (Scheme.Modules.pullback f).map (moduleHomCoefficientPullbackIso g M N hM hN).hom ≫
        (moduleHomCoefficientPullbackIso f ((Scheme.Modules.pullback g).obj M)
          ((Scheme.Modules.pullback g).obj N) hM.pullback hN.pullback).hom =
      (moduleHomCoefficientPullbackIso (f ≫ g) M N hM hN).hom ≫
        tensorModuleMap (dualMap ((Scheme.Modules.pullbackComp f g).hom.app N))
          ((Scheme.Modules.pullbackComp f g).inv.app M) := by
  let F := Scheme.Modules.pullback g
  let G := Scheme.Modules.pullback f
  let c := Scheme.Modules.pullbackComp f g
  let d := dualModulePullbackIso g N hN
  let d' := dualModulePullbackIso f (F.obj N) hN.pullback
  let d'' := dualModulePullbackIso (f ≫ g) N hN
  change c.inv.app (tensorModule (dualModule N) M) ≫
    G.map (pullbackTensorMap g (dualModule N) M ≫ tensorModuleMap d.hom (𝟙 (F.obj M))) ≫
      pullbackTensorMap f (dualModule (F.obj N)) (F.obj M) ≫
        tensorModuleMap d'.hom (𝟙 _) =
    (pullbackTensorMap (f ≫ g) (dualModule N) M ≫ tensorModuleMap d''.hom (𝟙 _)) ≫ _
  rw [G.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (pullbackTensorMap_naturality f d.hom (𝟙 (F.obj M)))]
  have ht := pullbackTensorMap_comp_inv g f (dualModule N) M
  rw [← reassoc_of% ht]
  simp only [← Category.assoc, ← tensorModuleMap_comp,
    Category.id_comp, Category.comp_id]
  have hd := dualModulePullbackIso_comp g f N hN
  change c.inv.app (dualModule N) ≫ G.map d.hom ≫ d'.hom =
    d''.hom ≫ dualMap (c.hom.app N) at hd
  rw [← Category.assoc] at hd
  change pullbackTensorMap (f ≫ g) (dualModule N) M ≫
    tensorModuleMap ((c.inv.app (dualModule N) ≫ G.map d.hom) ≫ d'.hom)
      (c.inv.app M ≫ G.map (𝟙 (F.obj M))) = _
  rw [hd, G.map_id]
  exact congrArg (fun q => pullbackTensorMap (f ≫ g) (dualModule N) M ≫
    tensorModuleMap (d''.hom ≫ dualMap (c.hom.app N)) q) (Category.comp_id (c.inv.app M))

/-- The scalar residual is contravariant in source transport and covariant in target transport. -/
theorem moduleMapScalarResidual_transport {A B C D : X.Modules}
    (a : A ⟶ B) (h : B ⟶ C) (b : C ⟶ D) :
    moduleMapScalarResidual (a ≫ h ≫ b) =
      tensorModuleMap (dualMap b) a ≫ moduleMapScalarResidual h := by
  change tensorModuleMap (𝟙 _) (a ≫ h ≫ b) ≫ moduleDualEvaluation D = _
  have interchange : tensorModuleMap (dualMap b) a =
      tensorModuleMap (𝟙 _) a ≫ tensorModuleMap (dualMap b) (𝟙 B) := by
    rw [← tensorModuleMap_comp]
    simp only [Category.id_comp, Category.comp_id]
  rw [interchange]
  change _ = tensorModuleMap (𝟙 _) a ≫ tensorModuleMap (dualMap b) (𝟙 B) ≫
    (tensorModuleMap (𝟙 _) h ≫ moduleDualEvaluation C)
  have interchange' : tensorModuleMap (dualMap b) (𝟙 B) ≫ tensorModuleMap (𝟙 _) h =
      tensorModuleMap (𝟙 _) h ≫ tensorModuleMap (dualMap b) (𝟙 C) := by
    simp only [← tensorModuleMap_comp, Category.id_comp, Category.comp_id]
  rw [← Category.assoc _ _ (moduleDualEvaluation C), interchange', Category.assoc,
    dualMap_evaluation']
  change _ = tensorModuleMap (𝟙 _) a ≫ tensorModuleMap (𝟙 _) h ≫
    (tensorModuleMap (𝟙 _) b ≫ moduleDualEvaluation D)
  simp only [← Category.assoc, ← tensorModuleMap_comp, Category.id_comp]

/-- Residual evaluation agrees with actual pullback in Hom coefficient coordinates. -/
@[reassoc] theorem moduleHomCoefficientPullbackIso_residual (g : T ⟶ X)
    {M N : X.Modules} (a : M ⟶ N)
    (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N) :
    (moduleHomCoefficientPullbackIso g M N hM hN).hom ≫
      moduleMapScalarResidual ((Scheme.Modules.pullback g).map a) =
    (Scheme.Modules.pullback g).map (moduleMapScalarResidual a) ≫
      (RealizationFamilies.unitModulePullbackIso g).hom := by
  let c := quasiCoherentPullbackTensorIso g
    (dualModule_isFiniteLocallyFree N hN).quasiCoherent hM.quasiCoherent
  apply (cancel_epi c.inv).mp
  change c.inv ≫ (c.hom ≫ tensorModuleMap (dualModulePullbackIso g N hN).hom (𝟙 _)) ≫ _ = _
  simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (moduleMapScalarResidual_pullback g a hM hN).symm

/-- Transport of an actual map along the canonical module pullback composition comparison. -/
def homMapPullback (g : T ⟶ X) (f : T' ⟶ T) {M N : X.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) :
    (Scheme.Modules.pullback (f ≫ g)).obj M ⟶ (Scheme.Modules.pullback (f ≫ g)).obj N :=
  (Scheme.Modules.pullbackComp f g).inv.app M ≫ (Scheme.Modules.pullback f).map a ≫
    (Scheme.Modules.pullbackComp f g).hom.app N

/-- Residuals of actual pulled-back maps are exactly pullbacks of their represented coefficient scalars. -/
theorem homMapPullback_residual (g : T ⟶ X) (f : T' ⟶ T)
    (M N : X.Modules) (hM : IsFiniteLocallyFreeModule M) (hN : IsFiniteLocallyFreeModule N)
    (a : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) :
    (moduleHomCoefficientPullbackIso (f ≫ g) M N hM hN).hom ≫
      moduleMapScalarResidual (homMapPullback g f a) =
    scalarMapPullback g f (tensorModule (dualModule N) M)
      ((moduleHomCoefficientPullbackIso g M N hM hN).hom ≫ moduleMapScalarResidual a) := by
  let F := Scheme.Modules.pullback g
  let G := Scheme.Modules.pullback f
  let c := Scheme.Modules.pullbackComp f g
  change _ ≫ moduleMapScalarResidual (c.inv.app M ≫ G.map a ≫ c.hom.app N) = _
  rw [moduleMapScalarResidual_transport, ← Category.assoc,
    ← moduleHomCoefficientPullbackIso_comp g f M N hM hN]
  simp only [Category.assoc]
  rw [moduleHomCoefficientPullbackIso_residual f a hM.pullback hN.pullback]
  simp only [scalarMapPullback, Functor.map_comp, Category.assoc]

/-- Scalar-map pullback commutes with actual precomposition in its original module. -/
theorem scalarMapPullback_precomp (g : T ⟶ X) (f : T' ⟶ T)
    {A B : X.Modules} (b : A ⟶ B)
    (a : (Scheme.Modules.pullback g).obj B ⟶ unitModule T) :
    (Scheme.Modules.pullback (f ≫ g)).map b ≫ scalarMapPullback g f B a =
      scalarMapPullback g f A ((Scheme.Modules.pullback g).map b ≫ a) := by
  let F := Scheme.Modules.pullback g
  let G := Scheme.Modules.pullback f
  let H := Scheme.Modules.pullback (f ≫ g)
  let c := Scheme.Modules.pullbackComp f g
  change H.map b ≫ c.inv.app B ≫ G.map a ≫ _ = c.inv.app A ≫ G.map (F.map b ≫ a) ≫ _
  have hn : H.map b ≫ c.inv.app B = c.inv.app A ≫ G.map (F.map b) := c.inv.naturality b
  rw [reassoc_of% hn, G.map_comp]
  simp only [Category.assoc]

/-- The actual point correspondence is characterized by its pulled-back scalar coefficient component. -/
theorem moduleHomBundleHomEquiv_coefficient {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    (g : T ⟶ X) (a : Over.mk g ⟶ moduleHomBundle M N hM hN) (i : I) :
    (moduleHomCoefficientPullbackIso g (M i) (N i) (hM i) (hN i)).hom ≫
      moduleMapScalarResidual (moduleHomBundleHomEquiv M N hM hN g a i) =
    (Scheme.Modules.pullback g).map (Sigma.ι (fun i => tensorModule (dualModule (N i)) (M i)) i) ≫
      moduleScalarSpaceHomEquiv (moduleHomCoefficientSheaf M N)
        (moduleHomCoefficientSheaf_quasiCoherent M N hM hN) g a := by
  rw [moduleHomBundleHomEquiv_residual, ← Category.assoc]
  simp only [Iso.hom_inv_id, Category.id_comp]

/-- Actual scalar residuals distinguish actual morphisms into finite locally free sheaves. -/
private theorem moduleMapScalarResidual_injective (M N : X.Modules)
    (hN : IsFiniteLocallyFreeModule N) :
    Function.Injective (moduleMapScalarResidual (M := M) (N := N)) := by
  intro a b hab
  apply (moduleScalarHomEquiv M N hN).symm.injective
  simpa only [moduleScalarHomEquiv_symm_apply] using hab

/-- Precomposition of arbitrary test-scheme points is exactly pullback of the represented actual module maps. -/
theorem moduleHomBundleHomEquiv_precomp {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    (g : T ⟶ X) (f : T' ⟶ T) (a : Over.mk g ⟶ moduleHomBundle M N hM hN) :
    moduleHomBundleHomEquiv M N hM hN (f ≫ g)
      ((Over.homMk f : Over.mk (f ≫ g) ⟶ Over.mk g) ≫ a) =
      fun i => homMapPullback g f (moduleHomBundleHomEquiv M N hM hN g a i) := by
  funext i
  apply moduleMapScalarResidual_injective _ _ ((hN i).pullback (f := f ≫ g))
  apply (cancel_epi (moduleHomCoefficientPullbackIso (f ≫ g) (M i) (N i) (hM i) (hN i)).hom).mp
  rw [moduleHomBundleHomEquiv_coefficient, homMapPullback_residual]
  rw [moduleScalarSpaceHomEquiv_precomp]
  exact (scalarMapPullback_precomp g f
    (Sigma.ι (fun i => tensorModule (dualModule (N i)) (M i)) i)
    (moduleScalarSpaceHomEquiv (moduleHomCoefficientSheaf M N)
      (moduleHomCoefficientSheaf_quasiCoherent M N hM hN) g a)).trans
    (congrArg (fun v => scalarMapPullback g f (tensorModule (dualModule (N i)) (M i)) v)
      (moduleHomBundleHomEquiv_coefficient M N hM hN g a i).symm)

/-- Equality of base maps changes the actual pulled modules through mathlib's canonical equality comparison. -/
theorem moduleHomBundleHomEquiv_congr_base {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    {g g' : T ⟶ X} (e : g = g') (a : Over.mk g ⟶ moduleHomBundle M N hM hN) :
    moduleHomBundleHomEquiv M N hM hN g'
      (Over.homMk a.left ((Over.w a).trans e)) =
      fun i => (Scheme.Modules.pullbackCongr e).inv.app (M i) ≫
        moduleHomBundleHomEquiv M N hM hN g a i ≫
          (Scheme.Modules.pullbackCongr e).hom.app (N i) := by
  subst g'
  have ha : (Over.homMk a.left (Over.w a) : Over.mk g ⟶ moduleHomBundle M N hM hN) = a := by
    ext
    rfl
  rw [ha]
  funext i
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- Actual Hom pullback along a slice test morphism includes its actual base triangle. -/
def homMapPullbackOver {g : T ⟶ X} {g' : T' ⟶ X}
    (t : Over.mk g' ⟶ Over.mk g) {M N : X.Modules}
    (a : (Scheme.Modules.pullback g).obj M ⟶ (Scheme.Modules.pullback g).obj N) :
    (Scheme.Modules.pullback g').obj M ⟶ (Scheme.Modules.pullback g').obj N :=
  (Scheme.Modules.pullbackCongr (Over.w t)).inv.app M ≫ homMapPullback g t.left a ≫
    (Scheme.Modules.pullbackCongr (Over.w t)).hom.app N

/-- The actual Hom-bundle point equivalence is natural for every slice test morphism. -/
theorem moduleHomBundleHomEquiv_precomp_over {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    {g : T ⟶ X} {g' : T' ⟶ X} (t : Over.mk g' ⟶ Over.mk g)
    (a : Over.mk g ⟶ moduleHomBundle M N hM hN) :
    moduleHomBundleHomEquiv M N hM hN g' (t ≫ a) =
      fun i => homMapPullbackOver t (moduleHomBundleHomEquiv M N hM hN g a i) := by
  obtain ⟨f, hf, rfl⟩ := Over.homMk_surjective t
  change T' ⟶ T at f
  change f ≫ g = g' at hf
  subst g'
  have result := moduleHomBundleHomEquiv_precomp M N hM hN g f a
  simpa only [homMapPullbackOver, Scheme.Modules.pullbackCongr, eqToIso_refl,
    Iso.refl_inv, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id] using result

/-- The tautological actual maps are obtained by evaluating the point equivalence on the identity slice point. -/
def moduleHomBundleUniversalMap {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i)) (i : I) :
    (Scheme.Modules.pullback (moduleHomBundle M N hM hN).hom).obj (M i) ⟶
      (Scheme.Modules.pullback (moduleHomBundle M N hM hN).hom).obj (N i) :=
  moduleHomBundleHomEquiv M N hM hN (moduleHomBundle M N hM hN).hom
    (Over.homMk (𝟙 _) (Category.id_comp _)) i

/-- Every actual represented module map is the pullback of the tautological map, with the slice triangle retained. -/
theorem moduleHomBundleHomEquiv_universal {I : Type u} (M N : I → X.Modules)
    (hM : ∀ i, IsFiniteLocallyFreeModule (M i)) (hN : ∀ i, IsFiniteLocallyFreeModule (N i))
    (g : T ⟶ X) (a : Over.mk g ⟶ moduleHomBundle M N hM hN) :
    moduleHomBundleHomEquiv M N hM hN g a =
      fun i => homMapPullbackOver a (moduleHomBundleUniversalMap M N hM hN i) := by
  let B := moduleHomBundle M N hM hN
  let idPoint : Over.mk B.hom ⟶ B := Over.homMk (𝟙 _) (Category.id_comp _)
  have comp : (a ≫ idPoint : Over.mk g ⟶ B) = a := by
    ext
    exact Category.comp_id _
  have result := moduleHomBundleHomEquiv_precomp_over M N hM hN a idPoint
  rw [comp] at result
  exact result

end

end SHIGURE.MinimalScheme
