import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientSheaf
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeSheafPullback
import Formal.SHIGURE.Part2.Schemes.AffinePullbackSectionsMonoidal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientEvaluation
import Formal.SHIGURE.Part2.MinimalScheme.HomBundleNaturality

/-! # Arbitrary pullback of actual bounded symmetric coefficient sheaves

The comparison uses the existing tensor, finite coproduct and dual
comparisons and the canonical degree comparison. No flatness condition is
imposed on the scheme morphism.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent MinimalScheme

variable {X Y : Scheme.{u}}

/-- The original input dual and every homogeneous degree commute with arbitrary pullback. -/
def symmetricDualDegreePullbackIso (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (n : ℕ) :
    (Scheme.Modules.pullback f).obj (symmetricDegreeSheaf (dualModule E) n) ≅
      symmetricDegreeSheaf (dualModule ((Scheme.Modules.pullback f).obj E)) n :=
  symmetricDegreePullbackIso f (dualModule E) (dualModule_isFiniteLocallyFree E hE) n ≪≫
    (symmetricDegreeSheafFunctor Y n).mapIso (dualModulePullbackIso f E hE)

/-- The whole finite sum, retaining every original degree, commutes with arbitrary pullback. -/
def boundedSymmetricDualSheafPullbackIso (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (boundedSymmetricDualSheaf E d) ≅
      boundedSymmetricDualSheaf ((Scheme.Modules.pullback f).obj E) d :=
  PreservesCoproduct.iso (Scheme.Modules.pullback f)
      (fun i : ULift.{u} (Fin (d+1)) => symmetricDegreeSheaf (dualModule E) i.down.val) ≪≫
    Sigma.mapIso (fun i : ULift.{u} (Fin (d+1)) => symmetricDualDegreePullbackIso f E hE i.down.val)

/-- The actual coefficient sheaf commutes with every scheme pullback, including nonflat ones. -/
def symmetricCoefficientPullbackIso (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (Scheme.Modules.pullback f).obj (symmetricCoefficientSheaf E F d) ≅
      symmetricCoefficientSheaf ((Scheme.Modules.pullback f).obj E)
        ((Scheme.Modules.pullback f).obj F) d :=
  quasiCoherentPullbackTensorIso f hF.quasiCoherent
      (boundedSymmetricDualSheaf_finiteLocallyFree E hE d).quasiCoherent ≪≫
    tensorModuleIso (Iso.refl _) (boundedSymmetricDualSheafPullbackIso f E hE d)

/-- On related affine opens, the dual-degree comparison retains every actual generator. -/
theorem symmetricDualDegreePullbackIso_affine_pure (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (n : ℕ)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (a : ULift.{u} (Fin n) → (dualModule E).val.obj (op U.1)) :
    (symmetricDualDegreePullbackIso f E hE n).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) n) U V inside
          (symmetricDegreePure (dualModule E) n (op U.1) a)) =
      symmetricDegreePure (dualModule ((Scheme.Modules.pullback f).obj E)) n (op V.1)
        (fun i => (dualModulePullbackIso f E hE).hom.val.app (op V.1)
          (affinePullbackSectionsMap f (dualModule E) U V inside (a i))) := by
  change (symmetricDegreeSheafMap (dualModulePullbackIso f E hE).hom n).val.app (op V.1)
      ((symmetricDegreePullbackMap f (dualModule E) n).val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) n) U V inside
          (symmetricDegreePure (dualModule E) n (op U.1) a))) = _
  rw [symmetricDegreePullbackMap_affine_pure, symmetricDegreeSheafMap_pure]

/-- The finite-sum comparison keeps the original degree inclusion. -/
theorem boundedSymmetricDualSheafPullbackIso_inclusion (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) (i : Fin (d + 1)) :
    (Scheme.Modules.pullback f).map (symmetricDegreeBoundedInclusion E d i) ≫
        (boundedSymmetricDualSheafPullbackIso f E hE d).hom =
      (symmetricDualDegreePullbackIso f E hE i.val).hom ≫
        symmetricDegreeBoundedInclusion ((Scheme.Modules.pullback f).obj E) d i := by
  have hp : (PreservesCoproduct.iso (Scheme.Modules.pullback f)
      (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)).hom =
      inv (sigmaComparison (Scheme.Modules.pullback f)
        (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)) := by
    apply (cancel_mono (sigmaComparison (Scheme.Modules.pullback f)
      (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val))).mp
    rw [IsIso.inv_hom_id]
    simpa only [PreservesCoproduct.inv_hom] using
      (PreservesCoproduct.iso (Scheme.Modules.pullback f)
        (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)).hom_inv_id
  rw [boundedSymmetricDualSheafPullbackIso, Iso.trans_hom, hp]
  change (Scheme.Modules.pullback f).map
      (Sigma.ι (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val) ⟨i⟩) ≫
      inv (sigmaComparison (Scheme.Modules.pullback f)
        (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) j.down.val)) ≫
      CategoryTheory.Limits.Sigma.map (fun j : ULift.{u} (Fin (d + 1)) =>
        (symmetricDualDegreePullbackIso f E hE j.down.val).hom) = _
  rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_map]
  rfl

/-- Actual affine sections of the bounded sum retain the named degree and all dual factors. -/
theorem boundedSymmetricDualSheafPullbackIso_affine_pure (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) (i : Fin (d + 1))
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (a : ULift.{u} (Fin i.val) → (dualModule E).val.obj (op U.1)) :
    (boundedSymmetricDualSheafPullbackIso f E hE d).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (boundedSymmetricDualSheaf E d) U V inside
          ((symmetricDegreeBoundedInclusion E d i).val.app (op U.1)
            (symmetricDegreePure (dualModule E) i.val (op U.1) a))) =
      (symmetricDegreeBoundedInclusion ((Scheme.Modules.pullback f).obj E) d i).val.app (op V.1)
        (symmetricDegreePure (dualModule ((Scheme.Modules.pullback f).obj E)) i.val (op V.1)
          (fun j => (dualModulePullbackIso f E hE).hom.val.app (op V.1)
            (affinePullbackSectionsMap f (dualModule E) U V inside (a j)))) := by
  have hn := affinePullbackSectionsMap_naturality f (symmetricDegreeBoundedInclusion E d i)
    U V inside (symmetricDegreePure (dualModule E) i.val (op U.1) a)
  have hc := congrArg
    (fun k => k.val.app (op V.1)
      (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) i.val) U V inside
        (symmetricDegreePure (dualModule E) i.val (op U.1) a)))
    (boundedSymmetricDualSheafPullbackIso_inclusion f E hE d i)
  change (boundedSymmetricDualSheafPullbackIso f E hE d).hom.val.app (op V.1)
      (((Scheme.Modules.pullback f).map (symmetricDegreeBoundedInclusion E d i)).val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) i.val) U V inside
          (symmetricDegreePure (dualModule E) i.val (op U.1) a))) =
    (symmetricDegreeBoundedInclusion ((Scheme.Modules.pullback f).obj E) d i).val.app (op V.1)
      ((symmetricDualDegreePullbackIso f E hE i.val).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricDegreeSheaf (dualModule E) i.val) U V inside
          (symmetricDegreePure (dualModule E) i.val (op U.1) a))) at hc
  rw [hn, symmetricDualDegreePullbackIso_affine_pure] at hc
  exact hc

/-- The actual coefficient comparison transports a pure affine coefficient
by the original output unit and the canonical finite-dual comparison. -/
theorem symmetricCoefficientPullbackIso_affine_pure (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (i : Fin (d + 1)) (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (y : F.val.obj (op U.1))
    (a : ULift.{u} (Fin i.val) → (dualModule E).val.obj (op U.1)) :
    (symmetricCoefficientPullbackIso f E F hE hF d).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (symmetricCoefficientSheaf E F d) U V inside
          (symmetricCoefficientPure E F d i (op U.1) y a)) =
      symmetricCoefficientPure ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F)
        d i (op V.1) (affinePullbackSectionsMap f F U V inside y)
        (fun j => (dualModulePullbackIso f E hE).hom.val.app (op V.1)
          (affinePullbackSectionsMap f (dualModule E) U V inside (a j))) := by
  change (tensorModuleMap (𝟙 ((Scheme.Modules.pullback f).obj F))
      (boundedSymmetricDualSheafPullbackIso f E hE d).hom).val.app (op V.1)
      ((pullbackTensorMap f F (boundedSymmetricDualSheaf E d)).val.app (op V.1)
        (affinePullbackSectionsMap f (tensorModule F (boundedSymmetricDualSheaf E d)) U V inside
          (tensorModulePure F (boundedSymmetricDualSheaf E d) (op U.1) y
            ((symmetricDegreeBoundedInclusion E d i).val.app (op U.1)
              (symmetricDegreePure (dualModule E) i.val (op U.1) a))))) = _
  rw [affinePullbackSectionsMap_tensor_pure, tensorModuleMap_pure]
  change tensorModulePure ((Scheme.Modules.pullback f).obj F)
      (boundedSymmetricDualSheaf ((Scheme.Modules.pullback f).obj E) d) (op V.1)
      (affinePullbackSectionsMap f F U V inside y)
      ((boundedSymmetricDualSheafPullbackIso f E hE d).hom.val.app (op V.1)
        (affinePullbackSectionsMap f (boundedSymmetricDualSheaf E d) U V inside
          ((symmetricDegreeBoundedInclusion E d i).val.app (op U.1)
            (symmetricDegreePure (dualModule E) i.val (op U.1) a)))) = _
  rw [boundedSymmetricDualSheafPullbackIso_affine_pure]
  rfl

/-- The normalized unit comparison reads the original map of section rings. -/
private theorem coefficient_unitPullback_section (f : Y ⟶ X) (U : X.Opensᵒᵖ)
    (r : X.presheaf.obj U) :
    (RealizationFamilies.unitModulePullbackIso f).hom.val.app (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (unitModule X)).val.app U r) =
        (f.app U.unop).hom r := by
  have h := RealizationFamilies.unitModulePullbackIso_homEquiv f
  rw [Adjunction.homEquiv_unit] at h
  exact congrArg (fun a => a.val.app U r) h

/-- The actual pullback adjunction unit is natural on every original section. -/
private theorem coefficient_pullbackMap_unit_section (f : Y ⟶ X) {M N : X.Modules}
    (a : M ⟶ N) (U : X.Opensᵒᵖ) (m : M.val.obj U) :
    ((Scheme.Modules.pullback f).map a).val.app (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U m) =
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).val.app U (a.val.app U m)) :=
  (congrArg (fun q => q.val.app U m)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality a)).symm

/-- The actual right tensor unit commutes with the original pullback comparisons. -/
theorem coefficient_tensorRightUnit_pullback (f : Y ⟶ X) (M : X.Modules) :
    pullbackTensorMap f M (unitModule X) ≫
        tensorModuleMap (𝟙 ((Scheme.Modules.pullback f).obj M))
          (RealizationFamilies.unitModulePullbackIso f).hom ≫
        (tensorModuleRightUnit ((Scheme.Modules.pullback f).obj M)).hom =
      (Scheme.Modules.pullback f).map (tensorModuleRightUnit M).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply tensorModule_hom_ext_pure
  intro U m r
  change (tensorModuleRightUnit ((Scheme.Modules.pullback f).obj M)).hom.val.app (op (f ⁻¹ᵁ U.unop))
      ((tensorModuleMap (𝟙 ((Scheme.Modules.pullback f).obj M))
        (RealizationFamilies.unitModulePullbackIso f).hom).val.app (op (f ⁻¹ᵁ U.unop))
        ((pullbackTensorMap f M (unitModule X)).val.app (op (f ⁻¹ᵁ U.unop))
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            (tensorModule M (unitModule X))).val.app U
            (tensorModulePure M (unitModule X) U m r)))) =
    ((Scheme.Modules.pullback f).map (tensorModuleRightUnit M).hom).val.app (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (tensorModule M (unitModule X))).val.app U (tensorModulePure M (unitModule X) U m r))
  have hp := pullbackTensorMap_unit_pure f M (unitModule X) U m r
  change (pullbackTensorMap f M (unitModule X)).val.app (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (tensorModule M (unitModule X))).val.app U (tensorModulePure M (unitModule X) U m r)) =
    tensorModulePure ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj (unitModule X))
      (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U m)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (unitModule X)).val.app U r) at hp
  rw [hp, tensorModuleMap_pure,
    tensorModuleRightUnit_pure, coefficient_unitPullback_section,
    coefficient_pullbackMap_unit_section, tensorModuleRightUnit_pure]
  change (f.app U.unop).hom r •
      (show ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ U.unop)) from
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U m) =
    (show ((Scheme.Modules.pullback f).obj M).val.obj (op (f ⁻¹ᵁ U.unop)) from
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U (r • m))
  exact ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U).hom.map_smul r m).symm

/-- The structure module is finite locally free by its standard affine rank-one presentations. -/
private theorem coefficient_unit_finiteLocallyFree : IsFiniteLocallyFreeModule (unitModule X) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  refine ⟨ModuleCat.of Γ(X, U.1) Γ(X, U.1),
    CoefficientDescent.finiteLocallyFree_iff_finite_projective.mpr ⟨inferInstance, inferInstance⟩, ⟨?_⟩⟩
  exact tildeSelf ≪≫ (RealizationFamilies.unitModulePullbackIso U.property.fromSpec).symm ≪≫
    ((Scheme.Modules.restrictFunctorIsoPullback U.property.fromSpec).app (unitModule X)).symm

/-- Invert the two initial comparisons in an abstract composition equation. -/
private theorem coefficient_inversePrefix {C : Type*} [Category C]
    {A B D E : C} (a : A ≅ B) (b : B ≅ D) (c : D ⟶ E) (d : A ≅ E)
    (h : a.hom ≫ b.hom ≫ c = d.hom) : c ≫ d.inv = b.inv ≫ a.inv := by
  apply (cancel_mono d.hom).mp
  rw [Category.assoc, d.inv_hom_id, Category.comp_id, ← h]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Point evaluation is the scalar residual followed by the inverse tensor right unit. -/
private theorem coefficient_dualEvaluate_eq (E : X.Modules) (x : unitModule X ⟶ E) :
    dualEvaluateAtPoint E x = (tensorModuleRightUnit (dualModule E)).inv ≫ moduleMapScalarResidual x := rfl

/-- Cancel an abstract adjacent forward and inverse isomorphism without concrete expansion. -/
private theorem coefficient_middleIso_cancel {C : Type*} [Category C]
    {A B D K : C} (a : A ⟶ B) (e : B ≅ D) (b : B ⟶ K) :
    a ≫ e.hom ≫ e.inv ≫ b = a ≫ b := by
  simp only [Iso.hom_inv_id_assoc]

/-- Evaluation of an actual pulled-back dual functional at the actual pulled-back point
is the pullback of its original scalar value. -/
theorem dualEvaluateAtPoint_pullback (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (x : unitModule X ⟶ E) :
    (dualModulePullbackIso f E hE).hom ≫
        dualEvaluateAtPoint ((Scheme.Modules.pullback f).obj E)
          ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x) =
      (Scheme.Modules.pullback f).map (dualEvaluateAtPoint E x) ≫
        (RealizationFamilies.unitModulePullbackIso f).hom := by
  let G := Scheme.Modules.pullback f
  let u := RealizationFamilies.unitModulePullbackIso f
  let d := dualModulePullbackIso f E hE
  let q := quasiCoherentPullbackTensorIso f
    (dualModule_isFiniteLocallyFree E hE).quasiCoherent
    (RealizationFamilies.unitModule_isQuasiCoherent X)
  let r := tensorModuleRightUnit (G.obj (dualModule E))
  have hr : r.hom ≫ G.map (tensorModuleRightUnit (dualModule E)).inv =
      tensorModuleMap (𝟙 _) u.inv ≫ q.inv := by
    exact coefficient_inversePrefix q (tensorModuleIso (Iso.refl _) u) r.hom
      (G.mapIso (tensorModuleRightUnit (dualModule E)))
      (coefficient_tensorRightUnit_pullback f (dualModule E))
  apply (cancel_epi r.hom).mp
  rw [coefficient_dualEvaluate_eq, coefficient_dualEvaluate_eq, G.map_comp]
  simp only [← Category.assoc]
  calc
    r.hom ≫ d.hom ≫ (tensorModuleRightUnit (dualModule (G.obj E))).inv ≫
        moduleMapScalarResidual (u.inv ≫ G.map x) =
      tensorModuleMap d.hom (𝟙 (unitModule Y)) ≫ moduleMapScalarResidual (u.inv ≫ G.map x) := by
        let e := tensorModuleRightUnit (dualModule (G.obj E))
        have hn := congrArg
          (fun a => a ≫ e.inv ≫
            moduleMapScalarResidual (u.inv ≫ G.map x))
          (tensorModuleRightUnit_naturality d.hom).symm
        simp only [Category.assoc] at hn
        change r.hom ≫ d.hom ≫ e.inv ≫ moduleMapScalarResidual (u.inv ≫ G.map x) =
          tensorModuleMap d.hom (𝟙 (unitModule Y)) ≫ e.hom ≫ e.inv ≫
            moduleMapScalarResidual (u.inv ≫ G.map x) at hn
        exact hn.trans (coefficient_middleIso_cancel _ e _)
    _ = tensorModuleMap d.hom u.inv ≫ moduleMapScalarResidual (G.map x) := by
        simp only [moduleMapScalarResidual, ← Category.assoc, ← tensorModuleMap_comp,
          Category.id_comp, Category.comp_id]
    _ = tensorModuleMap (𝟙 _) u.inv ≫
        (tensorModuleMap d.hom (𝟙 _) ≫ moduleMapScalarResidual (G.map x)) := by
        simp only [← Category.assoc, ← tensorModuleMap_comp, Category.id_comp, Category.comp_id]
    _ = tensorModuleMap (𝟙 _) u.inv ≫ q.inv ≫ G.map (moduleMapScalarResidual x) ≫ u.hom := by
        rw [← moduleMapScalarResidual_pullback f x coefficient_unit_finiteLocallyFree hE]
    _ = r.hom ≫ G.map (tensorModuleRightUnit (dualModule E)).inv ≫
        G.map (moduleMapScalarResidual x) ≫ u.hom := by
        have h := congrArg (fun a => a ≫ G.map (moduleMapScalarResidual x) ≫ u.hom) hr.symm
        simpa only [Category.assoc] using h

/-- Contravariance of the bounded actual dual degrees in their original input module. -/
def boundedDualSheafMap {E E' : X.Modules} (q : E' ⟶ E) (d : ℕ) :
    boundedSymmetricDualSheaf E d ⟶ boundedSymmetricDualSheaf E' d :=
  CategoryTheory.Limits.Sigma.map (fun i : ULift.{u} (Fin (d + 1)) =>
    symmetricDegreeSheafMap (dualMap q) i.down.val)

/-- Each named degree keeps the actual dual map under bounded coefficient transport. -/
theorem boundedDualSheafMap_inclusion {E E' : X.Modules} (q : E' ⟶ E)
    (d : ℕ) (i : Fin (d + 1)) :
    symmetricDegreeBoundedInclusion E d i ≫ boundedDualSheafMap q d =
      symmetricDegreeSheafMap (dualMap q) i.val ≫ symmetricDegreeBoundedInclusion E' d i :=
  CategoryTheory.Limits.Sigma.ι_map
    (fun j : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheafMap (dualMap q) j.down.val) ⟨i⟩

/-- Identity input transport fixes every bounded actual dual degree. -/
@[simp] theorem boundedDualSheafMap_id (E : X.Modules) (d : ℕ) :
    boundedDualSheafMap (𝟙 E) d = 𝟙 (boundedSymmetricDualSheaf E d) := by
  simp only [boundedDualSheafMap, dualMap_id, symmetricDegreeSheafMap_id,
    CategoryTheory.Limits.Sigma.map_id]
  rfl

/-- Bounded dual degrees preserve the contravariant composition order. -/
theorem boundedDualSheafMap_comp {E E' E'' : X.Modules} (q : E' ⟶ E) (r : E'' ⟶ E') (d : ℕ) :
    boundedDualSheafMap (r ≫ q) d = boundedDualSheafMap q d ≫ boundedDualSheafMap r d := by
  simp only [boundedDualSheafMap, dualMap_comp, symmetricDegreeSheafMap_comp,
    CategoryTheory.Limits.Sigma.map_comp_map]

/-- Evaluate an abstract pullback-adjoint map at an original section through its unit. -/
private theorem coefficient_adjoint_apply (f : Y ⟶ X) {M : X.Modules} {N : Y.Modules}
    (a : (Scheme.Modules.pullback f).obj M ⟶ N) (U : X.Opensᵒᵖ) (m : M.val.obj U) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N) a).val.app U m =
      a.val.app (op (f ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app U m) := by
  rw [Adjunction.homEquiv_unit]
  rfl

/-- Every actual homogeneous dual evaluation commutes with arbitrary scheme pullback. -/
theorem symmetricDegreeEvaluateAtPoint_pullback (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (x : unitModule X ⟶ E) (n : ℕ) :
    (symmetricDualDegreePullbackIso f E hE n).hom ≫
        symmetricDegreeEvaluateAtPoint ((Scheme.Modules.pullback f).obj E)
          ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x) n =
      (Scheme.Modules.pullback f).map (symmetricDegreeEvaluateAtPoint E x n) ≫
        (RealizationFamilies.unitModulePullbackIso f).hom := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply symmetricDegreeSheaf_hom_ext_pure (dualModule E) n
  intro U a
  rw [coefficient_adjoint_apply, coefficient_adjoint_apply]
  change (symmetricDegreeEvaluateAtPoint ((Scheme.Modules.pullback f).obj E)
      ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x) n).val.app
      (op (f ⁻¹ᵁ U.unop))
      ((symmetricDegreeSheafMap (dualModulePullbackIso f E hE).hom n).val.app (op (f ⁻¹ᵁ U.unop))
        ((symmetricDegreePullbackMap f (dualModule E) n).val.app (op (f ⁻¹ᵁ U.unop))
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            (symmetricDegreeSheaf (dualModule E) n)).val.app U
            (symmetricDegreePure (dualModule E) n U a)))) =
    (RealizationFamilies.unitModulePullbackIso f).hom.val.app (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullback f).map (symmetricDegreeEvaluateAtPoint E x n)).val.app
        (op (f ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (symmetricDegreeSheaf (dualModule E) n)).val.app U
          (symmetricDegreePure (dualModule E) n U a)))
  rw [symmetricDegreePullbackMap_pure_unit f (dualModule E) n U a,
    symmetricDegreeSheafMap_pure, symmetricDegreeEvaluateAtPoint_pure,
    coefficient_pullbackMap_unit_section, symmetricDegreeEvaluateAtPoint_pure,
    coefficient_unitPullback_section, map_prod]
  change (∏ i, (show Y.presheaf.obj (op (f ⁻¹ᵁ U.unop)) from
      moduleHomEval ((Scheme.Modules.pullback f).obj E) (unitModule Y) (f ⁻¹ᵁ U.unop)
        ((dualModulePullbackIso f E hE).hom.val.app (op (f ⁻¹ᵁ U.unop))
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule E)).val.app U (a i)))
        (((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x).val.app
          (op (f ⁻¹ᵁ U.unop)) (1 : Y.presheaf.obj (op (f ⁻¹ᵁ U.unop)))))) =
    ∏ i, (f.app U.unop).hom (show X.presheaf.obj U from
      moduleHomEval E (unitModule X) U.unop (a i) (x.val.app U (1 : X.presheaf.obj U)))
  apply Finset.prod_congr rfl
  intro i _
  have h := congrArg (fun q => q.val.app (op (f ⁻¹ᵁ U.unop))
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule E)).val.app U (a i)))
    (dualEvaluateAtPoint_pullback f E hE x)
  change (dualEvaluateAtPoint ((Scheme.Modules.pullback f).obj E)
      ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x)).val.app
      (op (f ⁻¹ᵁ U.unop))
      ((dualModulePullbackIso f E hE).hom.val.app (op (f ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule E)).val.app U (a i))) =
    (RealizationFamilies.unitModulePullbackIso f).hom.val.app (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullback f).map (dualEvaluateAtPoint E x)).val.app (op (f ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (dualModule E)).val.app U (a i))) at h
  rw [coefficient_pullbackMap_unit_section, coefficient_unitPullback_section,
    dualEvaluateAtPoint_section, dualEvaluateAtPoint_section] at h
  exact h

/-- Finite bounded dual evaluation retains every degree under arbitrary pullback. -/
theorem boundedSymmetricDualEvaluateAtPoint_pullback (f : Y ⟶ X) (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) (x : unitModule X ⟶ E) :
    (boundedSymmetricDualSheafPullbackIso f E hE d).hom ≫
        boundedSymmetricDualEvaluateAtPoint ((Scheme.Modules.pullback f).obj E) d
          ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x) =
      (Scheme.Modules.pullback f).map (boundedSymmetricDualEvaluateAtPoint E d x) ≫
        (RealizationFamilies.unitModulePullbackIso f).hom := by
  let G := Scheme.Modules.pullback f
  let A := fun i : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) i.down.val
  apply (cancel_epi (sigmaComparison G A)).mp
  apply CategoryTheory.Limits.Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
  change G.map (symmetricDegreeBoundedInclusion E d i.down) ≫
      (boundedSymmetricDualSheafPullbackIso f E hE d).hom ≫
        boundedSymmetricDualEvaluateAtPoint (G.obj E) d
          ((RealizationFamilies.unitModulePullbackIso f).inv ≫ G.map x) =
    G.map (symmetricDegreeBoundedInclusion E d i.down) ≫
      G.map (boundedSymmetricDualEvaluateAtPoint E d x) ≫
        (RealizationFamilies.unitModulePullbackIso f).hom
  calc
    _ = (symmetricDualDegreePullbackIso f E hE i.down.val).hom ≫
        (symmetricDegreeBoundedInclusion (G.obj E) d i.down ≫
          boundedSymmetricDualEvaluateAtPoint (G.obj E) d
            ((RealizationFamilies.unitModulePullbackIso f).inv ≫ G.map x)) := by
      rw [← Category.assoc, boundedSymmetricDualSheafPullbackIso_inclusion, Category.assoc]
    _ = (symmetricDualDegreePullbackIso f E hE i.down.val).hom ≫
        symmetricDegreeEvaluateAtPoint (G.obj E)
          ((RealizationFamilies.unitModulePullbackIso f).inv ≫ G.map x) i.down.val := by
      rw [boundedSymmetricDualEvaluateAtPoint_inclusion]
    _ = G.map (symmetricDegreeEvaluateAtPoint E x i.down.val) ≫
        (RealizationFamilies.unitModulePullbackIso f).hom :=
      symmetricDegreeEvaluateAtPoint_pullback f E hE x i.down.val
    _ = G.map (symmetricDegreeBoundedInclusion E d i.down ≫
        boundedSymmetricDualEvaluateAtPoint E d x) ≫
        (RealizationFamilies.unitModulePullbackIso f).hom := by
      rw [boundedSymmetricDualEvaluateAtPoint_inclusion]
    _ = _ := by rw [G.map_comp, Category.assoc]

/-- Combine actual tensor maps in the second factor while retaining the first identity. -/
private theorem coefficient_tensorSecond_comp {Z : Scheme.{u}}
    {M A B C : Z.Modules} (a : A ⟶ B) (b : B ⟶ C) :
    tensorModuleMap (𝟙 M) a ≫ tensorModuleMap (𝟙 M) b = tensorModuleMap (𝟙 M) (a ≫ b) := by
  rw [← tensorModuleMap_comp, Category.id_comp]

/-- The actual coefficient evaluation map commutes with every scheme pullback,
at the original point transported through the canonical unit comparison. -/
theorem coefficientEvaluationMap_pullback (f : Y ⟶ X) (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (x : unitModule X ⟶ E) :
    (symmetricCoefficientPullbackIso f E F hE hF d).hom ≫
        coefficientEvaluationMap ((Scheme.Modules.pullback f).obj E) ((Scheme.Modules.pullback f).obj F) d
          ((RealizationFamilies.unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map x) =
      (Scheme.Modules.pullback f).map (coefficientEvaluationMap E F d x) := by
  let G := Scheme.Modules.pullback f
  let u := RealizationFamilies.unitModulePullbackIso f
  let a := boundedSymmetricDualEvaluateAtPoint E d x
  let b := boundedSymmetricDualEvaluateAtPoint (G.obj E) d (u.inv ≫ G.map x)
  let p := (boundedSymmetricDualSheafPullbackIso f E hE d).hom
  have hp : p ≫ b = G.map a ≫ u.hom := boundedSymmetricDualEvaluateAtPoint_pullback f E hE d x
  have hn : pullbackTensorMap f F (boundedSymmetricDualSheaf E d) ≫
      tensorModuleMap (𝟙 (G.obj F)) (G.map a) =
    G.map (tensorModuleMap (𝟙 F) a) ≫ pullbackTensorMap f F (unitModule X) := by
    simpa only [CategoryTheory.Functor.map_id] using (pullbackTensorMap_naturality f (𝟙 F) a).symm
  change (pullbackTensorMap f F (boundedSymmetricDualSheaf E d) ≫
      tensorModuleMap (𝟙 (G.obj F)) p) ≫ (tensorModuleMap (𝟙 (G.obj F)) b ≫
        (tensorModuleRightUnit (G.obj F)).hom) = G.map (tensorModuleMap (𝟙 F) a ≫ (tensorModuleRightUnit F).hom)
  simp only [Category.assoc]
  calc
    _ = pullbackTensorMap f F (boundedSymmetricDualSheaf E d) ≫
        tensorModuleMap (𝟙 (G.obj F)) (p ≫ b) ≫ (tensorModuleRightUnit (G.obj F)).hom := by
      rw [← Category.assoc (tensorModuleMap (𝟙 (G.obj F)) p), coefficient_tensorSecond_comp]
    _ = pullbackTensorMap f F (boundedSymmetricDualSheaf E d) ≫
        tensorModuleMap (𝟙 (G.obj F)) (G.map a) ≫ tensorModuleMap (𝟙 (G.obj F)) u.hom ≫
          (tensorModuleRightUnit (G.obj F)).hom := by
      rw [hp, ← coefficient_tensorSecond_comp, Category.assoc]
    _ = G.map (tensorModuleMap (𝟙 F) a) ≫ pullbackTensorMap f F (unitModule X) ≫
        tensorModuleMap (𝟙 (G.obj F)) u.hom ≫ (tensorModuleRightUnit (G.obj F)).hom := by
      simpa only [Category.assoc] using
        (congrArg (fun q => q ≫ tensorModuleMap (𝟙 (G.obj F)) u.hom ≫
          (tensorModuleRightUnit (G.obj F)).hom) hn)
    _ = G.map (tensorModuleMap (𝟙 F) a) ≫ G.map (tensorModuleRightUnit F).hom := by
      rw [coefficient_tensorRightUnit_pullback]
    _ = _ := (G.map_comp _ _).symm

/-- The canonical degree pullback map is natural in the original module morphism. -/
theorem coefficient_degreePullback_naturality (f : Y ⟶ X) {M N : X.Modules}
    (q : M ⟶ N) (n : ℕ) :
    (Scheme.Modules.pullback f).map (symmetricDegreeSheafMap q n) ≫ symmetricDegreePullbackMap f N n =
      symmetricDegreePullbackMap f M n ≫ symmetricDegreeSheafMap ((Scheme.Modules.pullback f).map q) n := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply symmetricDegreeSheaf_hom_ext_pure M n
  intro U x
  rw [coefficient_adjoint_apply, coefficient_adjoint_apply]
  change (symmetricDegreePullbackMap f N n).val.app (op (f ⁻¹ᵁ U.unop))
      (((Scheme.Modules.pullback f).map (symmetricDegreeSheafMap q n)).val.app (op (f ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (symmetricDegreeSheaf M n)).val.app U
          (symmetricDegreePure M n U x))) =
    (symmetricDegreeSheafMap ((Scheme.Modules.pullback f).map q) n).val.app (op (f ⁻¹ᵁ U.unop))
      ((symmetricDegreePullbackMap f M n).val.app (op (f ⁻¹ᵁ U.unop))
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (symmetricDegreeSheaf M n)).val.app U
          (symmetricDegreePure M n U x)))
  rw [coefficient_pullbackMap_unit_section, symmetricDegreeSheafMap_pure,
    symmetricDegreePullbackMap_pure_unit f N n U (fun i => q.val.app U (x i)),
    symmetricDegreePullbackMap_pure_unit f M n U x, symmetricDegreeSheafMap_pure]
  apply congrArg (symmetricDegreePure ((Scheme.Modules.pullback f).obj N) n (op (f ⁻¹ᵁ U.unop)))
  funext i
  exact (coefficient_pullbackMap_unit_section f q U (x i)).symm

/-- Uncurrying a dual-valued map is its actual composite with the evaluation pairing. -/
private theorem coefficient_uncurryDual (M P : X.Modules) (a : P ⟶ dualModule M) :
    (homModuleHomEquiv M (unitModule X) P).symm a = tensorModuleMap a (𝟙 M) ≫ moduleDualEvaluation M := by
  apply (homModuleHomEquiv M (unitModule X) P).injective
  rw [Equiv.apply_symm_apply, homModuleHomEquiv_precomp]
  simp only [moduleDualEvaluation, Equiv.apply_symm_apply, Category.comp_id]

/-- Actual dual precomposition is determined by its original evaluation pairing. -/
private theorem coefficient_dualMap_evaluation {M N : X.Modules} (q : M ⟶ N) :
    tensorModuleMap (dualMap q) (𝟙 M) ≫ moduleDualEvaluation M = moduleMapScalarResidual q := by
  rw [← coefficient_uncurryDual]
  exact (homModuleHomEquiv M (unitModule X) (dualModule N)).symm_apply_apply _

/-- Tensoring with an identity preserves composition in the first factor. -/
private theorem coefficient_tensorFirst_comp {Z : Scheme.{u}} {A B C D : Z.Modules}
    (a : A ⟶ B) (b : B ⟶ C) :
    tensorModuleMap (a ≫ b) (𝟙 D) = tensorModuleMap a (𝟙 D) ≫ tensorModuleMap b (𝟙 D) := by
  simpa only [Category.id_comp] using (tensorModuleMap_comp a b (𝟙 D) (𝟙 D))

/-- Cancel the first forward arrow of an abstract isomorphism comparison. -/
private theorem coefficient_inv_prefix {C : Type*} [Category C]
    {A B D : C} (e : A ≅ B) (a : B ⟶ D) (b : A ⟶ D) (h : e.hom ≫ a = b) :
    e.inv ≫ b = a := by
  rw [← h, Iso.inv_hom_id_assoc]

/-- The actual finite-dual comparison respects the pullback identity constraint. -/
theorem coefficient_dualPullback_id (E : X.Modules) (hE : IsFiniteLocallyFreeModule E) :
    (dualModulePullbackIso (𝟙 X) E hE).hom ≫ dualMap ((Scheme.Modules.pullbackId X).inv.app E) =
      (Scheme.Modules.pullbackId X).hom.app (dualModule E) := by
  let G := Scheme.Modules.pullback (𝟙 X)
  let c := Scheme.Modules.pullbackId X
  let d := dualModulePullbackIso (𝟙 X) E hE
  let u := RealizationFamilies.unitModulePullbackIso (𝟙 X)
  let q := quasiCoherentPullbackTensorIso (𝟙 X)
    (dualModule_isFiniteLocallyFree E hE).quasiCoherent hE.quasiCoherent
  have he := dualModulePullbackIso_evaluation (𝟙 X) E hE
  change tensorModuleMap d.hom (𝟙 (G.obj E)) ≫ moduleDualEvaluation (G.obj E) =
    q.inv ≫ G.map (moduleDualEvaluation E) ≫ u.hom at he
  have hp : tensorModuleMap d.hom (c.inv.app E) ≫ moduleDualEvaluation (G.obj E) =
      tensorModuleMap (𝟙 (G.obj (dualModule E))) (c.inv.app E) ≫
        q.inv ≫ G.map (moduleDualEvaluation E) ≫ u.hom := by
    have h := congrArg (fun a => tensorModuleMap (𝟙 (G.obj (dualModule E))) (c.inv.app E) ≫ a) he
    simpa only [← Category.assoc, ← tensorModuleMap_comp, Category.id_comp, Category.comp_id] using h
  have hn : G.map (moduleDualEvaluation E) ≫ u.hom =
      c.hom.app (tensorModule (dualModule E) E) ≫ moduleDualEvaluation E := by
    change G.map (moduleDualEvaluation E) ≫ (RealizationFamilies.unitModulePullbackIso (𝟙 X)).hom = _
    rw [RealizationFamilies.unitModulePullbackIso_id]
    exact c.hom.naturality (moduleDualEvaluation E)
  have hq : q.inv ≫ c.hom.app (tensorModule (dualModule E) E) =
      tensorModuleMap (c.hom.app (dualModule E)) (c.hom.app E) :=
    coefficient_inv_prefix q _ _ (pullbackTensorMap_id (dualModule E) E)
  apply (homModuleHomEquiv E (unitModule X) (G.obj (dualModule E))).symm.injective
  rw [coefficient_uncurryDual, coefficient_uncurryDual, coefficient_tensorFirst_comp,
    Category.assoc, coefficient_dualMap_evaluation]
  change tensorModuleMap d.hom (𝟙 E) ≫ tensorModuleMap (𝟙 (dualModule (G.obj E))) (c.inv.app E) ≫
      moduleDualEvaluation (G.obj E) = tensorModuleMap (c.hom.app (dualModule E)) (𝟙 E) ≫ moduleDualEvaluation E
  rw [← Category.assoc, ← tensorModuleMap_comp]
  simp only [Category.id_comp]
  calc
    _ = tensorModuleMap (𝟙 (G.obj (dualModule E))) (c.inv.app E) ≫
        q.inv ≫ G.map (moduleDualEvaluation E) ≫ u.hom := hp
    _ = tensorModuleMap (𝟙 (G.obj (dualModule E))) (c.inv.app E) ≫
        q.inv ≫ c.hom.app (tensorModule (dualModule E) E) ≫ moduleDualEvaluation E := by rw [hn]
    _ = tensorModuleMap (𝟙 (G.obj (dualModule E))) (c.inv.app E) ≫
        tensorModuleMap (c.hom.app (dualModule E)) (c.hom.app E) ≫ moduleDualEvaluation E := by
      rw [reassoc_of% hq]
    _ = tensorModuleMap (c.hom.app (dualModule E)) (c.inv.app E ≫ c.hom.app E) ≫ moduleDualEvaluation E := by
      rw [← Category.assoc, ← tensorModuleMap_comp, Category.id_comp]
    _ = _ := by
      rw [c.inv_hom_id_app]
      rfl

/-- Each actual homogeneous dual degree respects pullback by the identity. -/
theorem symmetricDualDegreePullbackIso_id (E : X.Modules) (hE : IsFiniteLocallyFreeModule E) (n : ℕ) :
    (symmetricDualDegreePullbackIso (𝟙 X) E hE n).hom ≫
        symmetricDegreeSheafMap (dualMap ((Scheme.Modules.pullbackId X).inv.app E)) n =
      (Scheme.Modules.pullbackId X).hom.app (symmetricDegreeSheaf (dualModule E) n) := by
  change (symmetricDegreePullbackMap (𝟙 X) (dualModule E) n ≫
      symmetricDegreeSheafMap (dualModulePullbackIso (𝟙 X) E hE).hom n) ≫ _ = _
  rw [Category.assoc, ← symmetricDegreeSheafMap_comp, coefficient_dualPullback_id,
    symmetricDegreePullbackMap_id]

/-- Three canonical degree maps combine without expanding any concrete module sheaf. -/
private theorem coefficient_degreeMap_chain {Z : Scheme.{u}} {A B C D : Z.Modules}
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (n : ℕ) :
    symmetricDegreeSheafMap a n ≫ symmetricDegreeSheafMap b n ≫ symmetricDegreeSheafMap c n =
      symmetricDegreeSheafMap (a ≫ b ≫ c) n := by
  rw [← symmetricDegreeSheafMap_comp, ← symmetricDegreeSheafMap_comp]

/-- Every actual homogeneous dual degree respects the original module pullback composition constraint. -/
theorem symmetricDualDegreePullbackIso_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (E : X.Modules) (hE : IsFiniteLocallyFreeModule E) (n : ℕ) :
    (Scheme.Modules.pullbackComp g f).inv.app (symmetricDegreeSheaf (dualModule E) n) ≫
        (Scheme.Modules.pullback g).map (symmetricDualDegreePullbackIso f E hE n).hom ≫
        (symmetricDualDegreePullbackIso g ((Scheme.Modules.pullback f).obj E) hE.pullback n).hom =
      (symmetricDualDegreePullbackIso (g ≫ f) E hE n).hom ≫
        symmetricDegreeSheafMap (dualMap ((Scheme.Modules.pullbackComp g f).hom.app E)) n := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  let a := dualModulePullbackIso f E hE
  let b := dualModulePullbackIso g (F.obj E) hE.pullback
  let e := dualModulePullbackIso (g ≫ f) E hE
  change c.inv.app (symmetricDegreeSheaf (dualModule E) n) ≫
      G.map (symmetricDegreePullbackMap f (dualModule E) n ≫ symmetricDegreeSheafMap a.hom n) ≫
      (symmetricDegreePullbackMap g (dualModule (F.obj E)) n ≫ symmetricDegreeSheafMap b.hom n) =
    (symmetricDegreePullbackMap (g ≫ f) (dualModule E) n ≫ symmetricDegreeSheafMap e.hom n) ≫ _
  rw [G.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (coefficient_degreePullback_naturality g a.hom n)]
  rw [reassoc_of% (symmetricDegreePullbackMap_comp f (dualModule E) g n)]
  rw [coefficient_degreeMap_chain, ← symmetricDegreeSheafMap_comp]
  have hd := dualModulePullbackIso_comp f g E hE
  change c.inv.app (dualModule E) ≫ G.map a.hom ≫ b.hom =
    e.hom ≫ dualMap (c.hom.app E) at hd
  rw [hd]

/-- The complete finite sum respects the actual pullback identity constraint. -/
theorem boundedSymmetricDualSheafPullbackIso_id (E : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (d : ℕ) :
    (boundedSymmetricDualSheafPullbackIso (𝟙 X) E hE d).hom ≫
        boundedDualSheafMap ((Scheme.Modules.pullbackId X).inv.app E) d =
      (Scheme.Modules.pullbackId X).hom.app (boundedSymmetricDualSheaf E d) := by
  let G := Scheme.Modules.pullback (𝟙 X)
  let c := Scheme.Modules.pullbackId X
  let A := fun i : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) i.down.val
  apply (cancel_epi (sigmaComparison G A)).mp
  apply CategoryTheory.Limits.Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
  change G.map (symmetricDegreeBoundedInclusion E d i.down) ≫
      (boundedSymmetricDualSheafPullbackIso (𝟙 X) E hE d).hom ≫
        boundedDualSheafMap (c.inv.app E) d =
    G.map (symmetricDegreeBoundedInclusion E d i.down) ≫ c.hom.app (boundedSymmetricDualSheaf E d)
  rw [reassoc_of% (boundedSymmetricDualSheafPullbackIso_inclusion (𝟙 X) E hE d i.down),
    boundedDualSheafMap_inclusion]
  have h := congrArg (fun a => a ≫ symmetricDegreeBoundedInclusion E d i.down)
    (symmetricDualDegreePullbackIso_id E hE i.down.val)
  calc
    _ = c.hom.app (symmetricDegreeSheaf (dualModule E) i.down.val) ≫
        symmetricDegreeBoundedInclusion E d i.down := by
      simpa only [Category.assoc] using h
    _ = _ := (c.hom.naturality (symmetricDegreeBoundedInclusion E d i.down)).symm

/-- The complete finite sum respects the actual pullback composition constraint. -/
theorem boundedSymmetricDualSheafPullbackIso_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (E : X.Modules) (hE : IsFiniteLocallyFreeModule E) (d : ℕ) :
    (Scheme.Modules.pullbackComp g f).inv.app (boundedSymmetricDualSheaf E d) ≫
        (Scheme.Modules.pullback g).map (boundedSymmetricDualSheafPullbackIso f E hE d).hom ≫
        (boundedSymmetricDualSheafPullbackIso g ((Scheme.Modules.pullback f).obj E) hE.pullback d).hom =
      (boundedSymmetricDualSheafPullbackIso (g ≫ f) E hE d).hom ≫
        boundedDualSheafMap ((Scheme.Modules.pullbackComp g f).hom.app E) d := by
  let F := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  let H := Scheme.Modules.pullback (g ≫ f)
  let c := Scheme.Modules.pullbackComp g f
  let A := fun i : ULift.{u} (Fin (d + 1)) => symmetricDegreeSheaf (dualModule E) i.down.val
  apply (cancel_epi (sigmaComparison H A)).mp
  apply CategoryTheory.Limits.Sigma.hom_ext
  intro i
  rw [ι_comp_sigmaComparison_assoc, ι_comp_sigmaComparison_assoc]
  change H.map (symmetricDegreeBoundedInclusion E d i.down) ≫
      c.inv.app (boundedSymmetricDualSheaf E d) ≫
      G.map (boundedSymmetricDualSheafPullbackIso f E hE d).hom ≫
      (boundedSymmetricDualSheafPullbackIso g (F.obj E) hE.pullback d).hom =
    H.map (symmetricDegreeBoundedInclusion E d i.down) ≫
      (boundedSymmetricDualSheafPullbackIso (g ≫ f) E hE d).hom ≫ boundedDualSheafMap (c.hom.app E) d
  have hn := c.inv.naturality (symmetricDegreeBoundedInclusion E d i.down)
  rw [reassoc_of% hn]
  rw [← reassoc_of% (G.map_comp (F.map (symmetricDegreeBoundedInclusion E d i.down))
    (boundedSymmetricDualSheafPullbackIso f E hE d).hom)]
  rw [boundedSymmetricDualSheafPullbackIso_inclusion, G.map_comp]
  simp only [Category.assoc]
  rw [boundedSymmetricDualSheafPullbackIso_inclusion,
    reassoc_of% (boundedSymmetricDualSheafPullbackIso_inclusion (g ≫ f) E hE d i.down),
    boundedDualSheafMap_inclusion]
  have h := congrArg
    (fun a => a ≫ symmetricDegreeBoundedInclusion (G.obj (F.obj E)) d i.down)
    (symmetricDualDegreePullbackIso_comp f g E hE i.down.val)
  simpa only [Category.assoc] using h

/-- The canonical actual coefficient comparison respects the pullback identity. -/
theorem symmetricCoefficientPullbackIso_id (E F : X.Modules)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (symmetricCoefficientPullbackIso (𝟙 X) E F hE hF d).hom ≫
        tensorModuleMap ((Scheme.Modules.pullbackId X).hom.app F)
          (boundedDualSheafMap ((Scheme.Modules.pullbackId X).inv.app E) d) =
      (Scheme.Modules.pullbackId X).hom.app (symmetricCoefficientSheaf E F d) := by
  let c := Scheme.Modules.pullbackId X
  change (pullbackTensorMap (𝟙 X) F (boundedSymmetricDualSheaf E d) ≫
      tensorModuleMap (𝟙 _) (boundedSymmetricDualSheafPullbackIso (𝟙 X) E hE d).hom) ≫
      tensorModuleMap (c.hom.app F) (boundedDualSheafMap (c.inv.app E) d) = _
  rw [Category.assoc, ← tensorModuleMap_comp, Category.id_comp,
    boundedSymmetricDualSheafPullbackIso_id]
  exact pullbackTensorMap_id F (boundedSymmetricDualSheaf E d)

/-- The actual coefficient comparison respects composition, with output covariance and input contravariance. -/
theorem symmetricCoefficientPullbackIso_comp {Z : Scheme.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (E F : X.Modules) (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (Scheme.Modules.pullbackComp g f).inv.app (symmetricCoefficientSheaf E F d) ≫
        (Scheme.Modules.pullback g).map (symmetricCoefficientPullbackIso f E F hE hF d).hom ≫
        (symmetricCoefficientPullbackIso g ((Scheme.Modules.pullback f).obj E)
          ((Scheme.Modules.pullback f).obj F) hE.pullback hF.pullback d).hom =
      (symmetricCoefficientPullbackIso (g ≫ f) E F hE hF d).hom ≫
        tensorModuleMap ((Scheme.Modules.pullbackComp g f).inv.app F)
          (boundedDualSheafMap ((Scheme.Modules.pullbackComp g f).hom.app E) d) := by
  let P := Scheme.Modules.pullback f
  let G := Scheme.Modules.pullback g
  let c := Scheme.Modules.pullbackComp g f
  let B := boundedSymmetricDualSheaf E d
  let a := boundedSymmetricDualSheafPullbackIso f E hE d
  let b := boundedSymmetricDualSheafPullbackIso g (P.obj E) hE.pullback d
  let e := boundedSymmetricDualSheafPullbackIso (g ≫ f) E hE d
  change c.inv.app (tensorModule F B) ≫
      G.map (pullbackTensorMap f F B ≫ tensorModuleMap (𝟙 (P.obj F)) a.hom) ≫
      pullbackTensorMap g (P.obj F) (boundedSymmetricDualSheaf (P.obj E) d) ≫
      tensorModuleMap (𝟙 _) b.hom =
    (pullbackTensorMap (g ≫ f) F B ≫ tensorModuleMap (𝟙 _) e.hom) ≫ _
  rw [G.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (pullbackTensorMap_naturality g (𝟙 (P.obj F)) a.hom)]
  rw [← reassoc_of% (pullbackTensorMap_comp_inv f g F B)]
  simp only [← Category.assoc, ← tensorModuleMap_comp,
    Category.id_comp, Category.comp_id]
  have hb := boundedSymmetricDualSheafPullbackIso_comp f g E hE d
  change c.inv.app B ≫ G.map a.hom ≫ b.hom = e.hom ≫ boundedDualSheafMap (c.hom.app E) d at hb
  rw [← Category.assoc] at hb
  change pullbackTensorMap (g ≫ f) F B ≫
    tensorModuleMap (c.inv.app F ≫ G.map (𝟙 (P.obj F)))
      ((c.inv.app B ≫ G.map a.hom) ≫ b.hom) = _
  rw [hb, G.map_id]
  exact congrArg (fun q => pullbackTensorMap (g ≫ f) F B ≫
    tensorModuleMap q (e.hom ≫ boundedDualSheafMap (c.hom.app E) d))
      (Category.comp_id (c.inv.app F))

end SHIGURE.PolynomialRealizations
