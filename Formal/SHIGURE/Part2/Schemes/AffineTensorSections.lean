import Formal.SHIGURE.Part2.Schemes.ModuleTensorCoherence
import Formal.SHIGURE.Part2.Schemes.ModuleTensorComparisons
import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Formal.SHIGURE.Part2.Families.SchemeSections

/-! # Actual tensor sections on affine opens

The canonical map from the tensor of sections to sections of the actual
sheaf tensor is an isomorphism on affine opens for quasi-coherent inputs.

## Implementation notes

Affine tilde presentations construct an isomorphism, and the restriction
and sheafification adjunctions identify it with the canonical unit map.
The quasi-coherence assumptions supply the presentations; the comparison
is never supplied as an additional input.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped TensorProduct

noncomputable section

universe u

variable {X : Scheme.{u}} {U : X.Opens}

/-- The sheafification unit evaluated on a presheaf section. -/
private abbrev sheafUnitSection (P : X.PresheafOfModules) (V : X.Opensᵒᵖ)
    (p : P.obj V) :
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P).val.obj V :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app P).app V p

/-- The section normalization of the restriction/sheafification comparison
follows from uniqueness of left adjoints and their unit equation. -/
private theorem restrictSheafify_unit_adjunction {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsOpenImmersion f] (P : X.PresheafOfModules)
    (V : X.Opensᵒᵖ) (p : P.obj V) :
    (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).comp
      (restrictAdjunction f)).homEquiv P _
        ((restrictModuleSheafificationIso f).hom.app P)).app V p =
      sheafUnitSection ((restrictModulePresheafFunctor f).obj P)
        ((Opens.map f.base).op.obj V)
        (P.map (homOfLE (f.image_preimage_le V.unop)).op p) := by
  unfold restrictModuleSheafificationIso
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app]
  rfl

/-- Restriction and sheafification have the same generator map on every
related open. Abstract schemes keep the proof independent of affine charts. -/
private theorem restrictSheafify_unit_at {Y : Scheme.{u}}
    (f : Y ⟶ X) [IsOpenImmersion f] (P : X.PresheafOfModules)
    (V : X.Opens) (W : Y.Opens) (inside : W ≤ f ⁻¹ᵁ V) (p : P.obj (op V)) :
    ((restrictModuleSheafificationIso f).hom.app P).val.app (op W)
      (((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P).val.map
        (homOfLE ((f.image_mono inside).trans (f.image_preimage_le V))).op
          (sheafUnitSection P (op V) p)) =
      sheafUnitSection ((restrictModulePresheafFunctor f).obj P) (op W)
        (P.map (homOfLE ((f.image_mono inside).trans (f.image_preimage_le V))).op p) := by
  let S : X.Modules := (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P
  let Q := (restrictModulePresheafFunctor f).obj P
  let i : W ⟶ f ⁻¹ᵁ V := homOfLE inside
  have h := restrictSheafify_unit_adjunction f P (op V) p
  rw [Adjunction.comp_homEquiv] at h
  change ((restrictModuleSheafificationIso f).hom.app P).val.app (op (f ⁻¹ᵁ V))
      ((((restrictAdjunction f).unit.app S).val.app (op V))
        (sheafUnitSection P (op V) p)) = _ at h
  have h' := congrArg
    (((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.val)).obj Q).val.map i.op) h
  have natural := PresheafOfModules.naturality_apply
    ((restrictModuleSheafificationIso f).hom.app P).val i.op
    ((((restrictAdjunction f).unit.app S).val.app (op V))
      (sheafUnitSection P (op V) p))
  have unitNatural := PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.val)).unit.app Q) i.op
    (P.map (homOfLE (f.image_preimage_le V)).op p)
  erw [← natural, ← unitNatural] at h'
  have hu := restrictAdjunction_unit_app_app f S V
  have hup := congrArg (fun k => k (sheafUnitSection P (op V) p)) hu
  change (((restrictAdjunction f).unit.app S).val.app (op V))
      (sheafUnitSection P (op V) p) =
    S.presheaf.map (homOfLE (f.image_preimage_le V)).op (sheafUnitSection P (op V) p) at hup
  rw [hup] at h'
  change ((restrictModuleSheafificationIso f).hom.app P).val.app (op W)
      (S.val.map (f.opensFunctor.map i).op
        (S.val.map (homOfLE (f.image_preimage_le V)).op
          (sheafUnitSection P (op V) p))) =
    sheafUnitSection Q (op W)
      (P.map (f.opensFunctor.map i).op (P.map (homOfLE (f.image_preimage_le V)).op p)) at h'
  rw [← S.val.map_comp_apply, ← P.map_comp_apply] at h'
  have equal : (homOfLE (f.image_preimage_le V)).op ≫ (f.opensFunctor.map i).op =
      (homOfLE ((f.image_mono inside).trans (f.image_preimage_le V))).op :=
    Subsingleton.elim _ _
  rw [equal] at h'
  exact h'

/-- Restriction of a sheafification generator to an affine chart is the
sheafification generator of the restricted presheaf. -/
private theorem restrictSheafify_unit_top (hU : IsAffineOpen U)
    (P : X.PresheafOfModules) (p : P.obj (op U)) :
    let f := hU.fromSpec
    let inside : f ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) ≤ U :=
      (f.image_le_opensRange ⊤).trans hU.opensRange_fromSpec.le
    ((restrictModuleSheafificationIso f).hom.app P).val.app (op ⊤)
      (((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P).val.map
        (homOfLE inside).op (sheafUnitSection P (op U) p)) =
      sheafUnitSection ((restrictModulePresheafFunctor f).obj P) (op ⊤)
        (P.map (homOfLE inside).op p) :=
  restrictSheafify_unit_at hU.fromSpec P U ⊤ hU.fromSpec_preimage_self.symm.le p

/-- Reading affine chart sections and then restricting to its image
recovers the original chart section. -/
private theorem affineModuleSectionsIso_map_hom (hU : IsAffineOpen U)
    (M : X.Modules) (a : moduleSpecΓFunctor.obj (M.restrict hU.fromSpec)) :
    M.presheaf.map
      (homOfLE ((hU.fromSpec.image_le_opensRange ⊤).trans hU.opensRange_fromSpec.le)).op
      ((affineModuleSectionsIso hU M).hom a) = a := by
  rw [affineModuleSectionsIso_hom_apply]
  rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
  have equal : (eqToHom
      (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec).symm).op ≫
      (homOfLE ((hU.fromSpec.image_le_opensRange ⊤).trans hU.opensRange_fromSpec.le)).op =
      𝟙 (op (hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens))) := Subsingleton.elim _ _
  rw [equal, M.presheaf.map_id]
  rfl

/-- Sheafifying a presheaf morphism preserves its specified generator. -/
private theorem sheafifyMap_unit {Y : Scheme.{u}}
    {P Q : Y.PresheafOfModules} (g : P ⟶ Q) (V : Y.Opensᵒᵖ) (p : P.obj V) :
    ((PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.val)).map g).val.app V
      (sheafUnitSection P V p) = sheafUnitSection Q V (g.app V p) := by
  exact congr($((PresheafOfModules.sheafificationAdjunction
    (𝟙 Y.ringCatSheaf.val)).unit.naturality g).app V p).symm

/-- The inverse restriction tensor comparison sends pure chart sections
to the original ambient tensor generator before reading the affine open. -/
private theorem restrictTensorModuleIso_inv_pure (hU : IsAffineOpen U)
    (M N : X.Modules)
    (a : moduleSpecΓFunctor.obj (M.restrict hU.fromSpec))
    (b : moduleSpecΓFunctor.obj (N.restrict hU.fromSpec)) :
    (restrictTensorModuleIso hU.fromSpec M N).inv.val.app (op ⊤)
      (tensorModulePure (M.restrict hU.fromSpec) (N.restrict hU.fromSpec) (op ⊤) a b) =
      (tensorModule M N).presheaf.map
        (homOfLE ((hU.fromSpec.image_le_opensRange ⊤).trans hU.opensRange_fromSpec.le)).op
        (tensorModulePure M N (op U)
          ((affineModuleSectionsIso hU M).hom a) ((affineModuleSectionsIso hU N).hom b)) := by
  let f := hU.fromSpec
  let P := tensorPresheaf M N
  let e := (restrictModuleSheafificationIso f).app P
  let q := restrictTensorPresheafIso f M N
  let E := (SheafOfModules.evaluation (Spec Γ(X, U)).ringCatSheaf (op ⊤)).mapIso e
  apply E.toLinearEquiv.injective
  change e.hom.val.app (op ⊤)
      (e.inv.val.app (op ⊤)
        (((PresheafOfModules.sheafification (𝟙 (Spec Γ(X, U)).ringCatSheaf.val)).map
          q.hom).val.app (op ⊤)
          (tensorModulePure (M.restrict f) (N.restrict f) (op ⊤) a b))) = _
  have cancel (z : ((PresheafOfModules.sheafification
      (𝟙 (Spec Γ(X, U)).ringCatSheaf.val)).obj
      ((restrictModulePresheafFunctor f).obj P)).val.obj (op ⊤)) :
      e.hom.val.app (op ⊤) (e.inv.val.app (op ⊤) z) = z :=
    congr($(e.inv_hom_id).val.app (op ⊤) z)
  rw [cancel]
  have unit := restrictSheafify_unit_top hU P
    ((affineModuleSectionsIso hU M).hom a ⊗ₜ[Γ(X, U)] (affineModuleSectionsIso hU N).hom b)
  change ((PresheafOfModules.sheafification (𝟙 (Spec Γ(X, U)).ringCatSheaf.val)).map
    q.hom).val.app (op ⊤)
      (tensorModulePure (M.restrict f) (N.restrict f) (op ⊤) a b) =
    e.hom.val.app (op ⊤)
      (((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P).val.map
        (homOfLE ((f.image_le_opensRange ⊤).trans hU.opensRange_fromSpec.le)).op
        (sheafUnitSection P (op U)
          ((affineModuleSectionsIso hU M).hom a ⊗ₜ[Γ(X, U)]
            (affineModuleSectionsIso hU N).hom b)))
  erw [unit]
  change ((PresheafOfModules.sheafification (𝟙 (Spec Γ(X, U)).ringCatSheaf.val)).map
      q.hom).val.app (op ⊤)
      (sheafUnitSection (tensorPresheaf (M.restrict f) (N.restrict f)) (op ⊤)
        (a ⊗ₜ[(Spec Γ(X, U)).presheaf.obj (op ⊤)] b)) = _
  rw [sheafifyMap_unit]
  change sheafUnitSection ((restrictModulePresheafFunctor f).obj P) (op ⊤)
      (a ⊗ₜ[X.presheaf.obj (op (f ''ᵁ (⊤ : (Spec Γ(X, U)).Opens)))] b) = _
  erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
  erw [affineModuleSectionsIso_map_hom hU M a, affineModuleSectionsIso_map_hom hU N b]

/-- The canonical affine section readout carries the inverse restriction
tensor comparison to the original sheafification unit. -/
private theorem affineModuleSectionsIso_tensor_pure (hU : IsAffineOpen U)
    (M N : X.Modules)
    (a : moduleSpecΓFunctor.obj (M.restrict hU.fromSpec))
    (b : moduleSpecΓFunctor.obj (N.restrict hU.fromSpec)) :
    (affineModuleSectionsIso hU (tensorModule M N)).hom
      ((restrictTensorModuleIso hU.fromSpec M N).inv.val.app (op ⊤)
        (tensorModulePure (M.restrict hU.fromSpec) (N.restrict hU.fromSpec) (op ⊤) a b)) =
      tensorModulePure M N (op U)
        ((affineModuleSectionsIso hU M).hom a) ((affineModuleSectionsIso hU N).hom b) := by
  rw [restrictTensorModuleIso_inv_pure, affineModuleSectionsIso_hom_apply]
  change (tensorModule M N).presheaf.map _ ((tensorModule M N).presheaf.map _ _) = _
  rw [← AddCommGrpCat.comp_apply, ← Functor.map_comp]
  have equal :
      (homOfLE ((hU.fromSpec.image_le_opensRange ⊤).trans hU.opensRange_fromSpec.le)).op ≫
        (eqToHom (hU.fromSpec.image_top_eq_opensRange.trans hU.opensRange_fromSpec).symm).op =
        𝟙 (op U) := Subsingleton.elim _ _
  rw [equal, (tensorModule M N).presheaf.map_id]
  rfl


/-- Tensoring actual affine tilde presentations constructs a presentation
of the actual sheaf tensor, through the existing affine tensor comparison. -/
private def tensorPresentationIso (hU : IsAffineOpen U) (M N : X.Modules)
    (A B : ModuleCat.{u} Γ(X, U))
    (eA : tilde A ≅ M.restrict hU.fromSpec) (eB : tilde B ≅ N.restrict hU.fromSpec) :
    tilde (ModuleCat.of Γ(X, U) (A ⊗[Γ(X, U)] B)) ≅ (tensorModule M N).restrict hU.fromSpec :=
  ((tildeTensorIso Γ(X, U)).app (A, B)).symm ≪≫
    tensorModuleIso eA eB ≪≫ (restrictTensorModuleIso hU.fromSpec M N).symm

/-- At the top open, the inverse tilde tensor comparison preserves the
coefficient pure tensor through the sheafification unit. -/
private theorem tildeTensorIso_inv_top {R : CommRingCat.{u}}
    (A B : ModuleCat.{u} R) (a : A) (b : B) :
    ((tildeTensorIso R).app (A, B)).inv.val.app (op ⊤)
      (StructureSheaf.toOpenₗ R (A ⊗[R] B) ⊤ (a ⊗ₜ[R] b)) =
      tensorModulePure (tilde A) (tilde B) (op ⊤)
        (StructureSheaf.toOpenₗ R A ⊤ a) (StructureSheaf.toOpenₗ R B ⊤ b) := by
  have h := tildeTensorMap_toOpen R A B a b (1 : R)
  erw [PrimeSpectrum.basicOpen_one] at h
  have result := congrArg (((tildeTensorIso R).app (A, B)).inv.val.app (op ⊤)) h
  exact result.symm.trans
    (congr($(((tildeTensorIso R).app (A, B)).hom_inv_id).val.app (op ⊤)
      (tensorModulePure (tilde A) (tilde B) (op ⊤)
        (StructureSheaf.toOpenₗ R A ⊤ a) (StructureSheaf.toOpenₗ R B ⊤ b))))

/-- The affine tensor presentation carries coefficient pure tensors to
the canonical pure generators of the original module sheaves. -/
private theorem tensorPresentationSections_pure (hU : IsAffineOpen U) (M N : X.Modules)
    (A B : ModuleCat.{u} Γ(X, U))
    (eA : tilde A ≅ M.restrict hU.fromSpec) (eB : tilde B ≅ N.restrict hU.fromSpec)
    (a : A) (b : B) :
    (affinePresentationSectionsIso hU (tensorModule M N) (ModuleCat.of Γ(X, U) (A ⊗[Γ(X, U)] B))
      (tensorPresentationIso hU M N A B eA eB)).hom (a ⊗ₜ[Γ(X, U)] b) =
      tensorModulePure M N (op U)
        ((affinePresentationSectionsIso hU M A eA).hom a)
        ((affinePresentationSectionsIso hU N B eB).hom b) := by
  change (affineModuleSectionsIso hU (tensorModule M N)).hom
    ((restrictTensorModuleIso hU.fromSpec M N).inv.val.app (op ⊤)
      ((tensorModuleMap eA.hom eB.hom).val.app (op ⊤)
        (((tildeTensorIso Γ(X, U)).app (A, B)).inv.val.app (op ⊤)
          (StructureSheaf.toOpenₗ Γ(X, U) (A ⊗[Γ(X, U)] B) ⊤ (a ⊗ₜ[Γ(X, U)] b))))) = _
  rw [tildeTensorIso_inv_top, tensorModuleMap_pure, affineModuleSectionsIso_tensor_pure]
  rfl

/-- Coefficient tensor sections of two affine presentations identify with
the actual sections of the tensor sheaf. This comparison will be identified
with the original canonical section map. -/
private def presentationTensorSectionsEquiv (hU : IsAffineOpen U) (M N : X.Modules)
    (A B : ModuleCat.{u} Γ(X, U))
    (eA : tilde A ≅ M.restrict hU.fromSpec) (eB : tilde B ≅ N.restrict hU.fromSpec) :
    (M.val.obj (op U) ⊗[Γ(X, U)] N.val.obj (op U)) ≃ₗ[Γ(X, U)]
      (tensorModule M N).val.obj (op U) :=
  (TensorProduct.congr (affinePresentationSectionsIso hU M A eA).toLinearEquiv
    (affinePresentationSectionsIso hU N B eB).toLinearEquiv).symm.trans
      (affinePresentationSectionsIso hU (tensorModule M N) (ModuleCat.of Γ(X, U) (A ⊗[Γ(X, U)] B))
        (tensorPresentationIso hU M N A B eA eB)).toLinearEquiv

/-- The presentation-based affine tensor comparison is the canonical
sheafification unit on every pure tensor of original sections. -/
private theorem presentationTensorSectionsEquiv_pure (hU : IsAffineOpen U)
    (M N : X.Modules) (A B : ModuleCat.{u} Γ(X, U))
    (eA : tilde A ≅ M.restrict hU.fromSpec) (eB : tilde B ≅ N.restrict hU.fromSpec)
    (m : M.val.obj (op U)) (n : N.val.obj (op U)) :
    presentationTensorSectionsEquiv hU M N A B eA eB (m ⊗ₜ[Γ(X, U)] n) =
      tensorModulePure M N (op U) m n := by
  change (affinePresentationSectionsIso hU (tensorModule M N) (ModuleCat.of Γ(X, U) (A ⊗[Γ(X, U)] B))
    (tensorPresentationIso hU M N A B eA eB)).hom
      ((affinePresentationSectionsIso hU M A eA).inv m ⊗ₜ[Γ(X, U)]
        (affinePresentationSectionsIso hU N B eB).inv n) = _
  rw [tensorPresentationSections_pure]
  congr 1
  · exact (affinePresentationSectionsIso hU M A eA).toLinearEquiv.apply_symm_apply m
  · exact (affinePresentationSectionsIso hU N B eB).toLinearEquiv.apply_symm_apply n

/-- On every affine open, quasi-coherent inputs make the actual canonical
tensor-of-sections map bijective. The two presentations are supplied by
quasi-coherence and the normalization identifies the resulting comparison. -/
theorem affine_sectionTensorMap_bijective (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (V : X.affineOpens) :
    Function.Bijective (SHIGURE.RealizationFamilies.sectionTensorMap M N V.1) := by
  obtain ⟨A, ⟨eA⟩⟩ := hM V
  obtain ⟨B, ⟨eB⟩⟩ := hN V
  let E := presentationTensorSectionsEquiv V.property M N A B eA eB
  have equal : E.toLinearMap = SHIGURE.RealizationFamilies.sectionTensorMap M N V.1 := by
    apply TensorProduct.ext'
    intro m n
    exact presentationTensorSectionsEquiv_pure V.property M N A B eA eB m n
  rw [← equal]
  exact E.bijective

/-- The canonical affine tensor section equivalence for quasi-coherent
module sheaves. Its forward map is exactly the existing section tensor map. -/
def affineSectionTensorEquiv (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (V : X.affineOpens) :
    (M.val.obj (op V.1) ⊗[Γ(X, V.1)] N.val.obj (op V.1)) ≃ₗ[Γ(X, V.1)]
      (tensorModule M N).val.obj (op V.1) :=
  LinearEquiv.ofBijective (SHIGURE.RealizationFamilies.sectionTensorMap M N V.1)
    (affine_sectionTensorMap_bijective M N hM hN V)

/-- The affine tensor equivalence has exactly the existing canonical
section map as its forward linear map. This API permits arbitrary sections. -/
theorem affineSectionTensorEquiv_toLinearMap (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (V : X.affineOpens) :
    (affineSectionTensorEquiv M N hM hN V).toLinearMap =
      SHIGURE.RealizationFamilies.sectionTensorMap M N V.1 := rfl

/-- The canonical affine tensor equivalence sends a pure coefficient
tensor to the original sheafification generator. -/
theorem affineSectionTensorEquiv_pure (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (V : X.affineOpens)
    (m : M.val.obj (op V.1)) (n : N.val.obj (op V.1)) :
    affineSectionTensorEquiv M N hM hN V (m ⊗ₜ[Γ(X, V.1)] n) =
      tensorModulePure M N (op V.1) m n := rfl

/-- The inverse affine tensor comparison recovers the original pure
coefficient tensor from its canonical sheafification generator. -/
theorem affineSectionTensorEquiv_inv_pure (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) (V : X.affineOpens)
    (m : M.val.obj (op V.1)) (n : N.val.obj (op V.1)) :
    (affineSectionTensorEquiv M N hM hN V).symm (tensorModulePure M N (op V.1) m n) =
      m ⊗ₜ[Γ(X, V.1)] n :=
  (affineSectionTensorEquiv M N hM hN V).symm_apply_apply _

/-- The affine tensor equivalence commutes with the actual restriction
maps on pure generators, with the section rings restricted semilinearly. -/
theorem affineSectionTensorEquiv_restrict_pure (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (V W : X.affineOpens) (i : W.1 ⟶ V.1)
    (m : M.val.obj (op V.1)) (n : N.val.obj (op V.1)) :
    (tensorModule M N).val.map i.op
      (affineSectionTensorEquiv M N hM hN V (m ⊗ₜ[Γ(X, V.1)] n)) =
      affineSectionTensorEquiv M N hM hN W
        (M.val.map i.op m ⊗ₜ[Γ(X, W.1)] N.val.map i.op n) :=
  tensorModulePure_restrict M N i.op m n


/-- The affine tensor equivalence commutes with restriction on arbitrary
section tensors, using the actual sectionwise tensor restriction map. -/
theorem affineSectionTensorEquiv_restrict (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (V W : X.affineOpens) (i : W.1 ⟶ V.1)
    (t : (tensorPresheaf M N).obj (op V.1)) :
    (tensorModule M N).val.map i.op (affineSectionTensorEquiv M N hM hN V t) =
      affineSectionTensorEquiv M N hM hN W ((tensorPresheaf M N).map i.op t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m n => exact affineSectionTensorEquiv_restrict_pure M N hM hN V W i m n
  | add t s ht hs => simp only [map_add, ht, hs]

/-- The inverse affine tensor equivalence commutes with restriction of
arbitrary actual tensor-sheaf sections. -/
theorem affineSectionTensorEquiv_inv_restrict (M N : X.Modules)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (V W : X.affineOpens) (i : W.1 ⟶ V.1)
    (t : (tensorModule M N).val.obj (op V.1)) :
    (affineSectionTensorEquiv M N hM hN W).symm ((tensorModule M N).val.map i.op t) =
      (tensorPresheaf M N).map i.op ((affineSectionTensorEquiv M N hM hN V).symm t) := by
  have h := affineSectionTensorEquiv_restrict M N hM hN V W i
    ((affineSectionTensorEquiv M N hM hN V).symm t)
  rw [LinearEquiv.apply_symm_apply] at h
  exact (affineSectionTensorEquiv M N hM hN W).symm_apply_eq.mpr h

end

end SHIGURE.SchemeDescent
