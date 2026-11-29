import Formal.SHIGURE.Part2.Schemes.ModuleHom
import Formal.SHIGURE.Part2.Schemes.TensorPullback
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! # Coherence maps for the actual sheaf tensor product

These are the symmetry, associativity and unit comparisons of the tensor
in Definition 6.1, together with their section computations and naturality.
They apply to all module sheaves, with no quasi-coherence assumption.

## Implementation notes

The maps descend sectionwise tensor maps through module sheafification.
The unit comparison uses the counit of the fully faithful sheaf inclusion.
For associativity, the local tensor-Hom equivalence is extended to an
arbitrary presheaf external factor. Its compatibility with sheafification
shows that sheafifying one tensor factor preserves the sheafified tensor.
The associator then descends the ordinary sectionwise associator.
Consequently the carriers remain the actual sheafified tensor products;
modules of global sections do not enter the construction.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Scheme.Modules

noncomputable section

universe u

variable {X : Scheme.{u}}

/-- The pure section generator of the actual tensor sheaf, obtained from
the unit of module sheafification. This API supports the operations of (6.1). -/
def tensorModulePure (M N : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) : (tensorModule M N).val.obj U :=
  (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    (tensorPresheaf M N)).app U) (m ⊗ₜ[X.presheaf.obj U] n)

/-- API for the universal property: its presheaf morphism evaluates a pure
tensor by applying the sheaf morphism to the pure section generator. -/
theorem tensorModuleHomEquiv_pure {M N K : X.Modules}
    (f : tensorModule M N ⟶ K) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) :
    (tensorModuleHomEquiv M N K f).app U (m ⊗ₜ[X.presheaf.obj U] n) =
      f.val.app U (tensorModulePure M N U m n) := rfl

/-- Sectionwise symmetry is a morphism of tensor presheaves. Its
naturality follows from the semilinear restriction formula for pure tensors. -/
def tensorPresheafComm (M N : X.Modules) : tensorPresheaf M N ≅ tensorPresheaf N M :=
  PresheafOfModules.isoMk
    (fun U => (TensorProduct.comm (X.presheaf.obj U) (M.val.obj U) (N.val.obj U)).toModuleIso)
    (by
      intro U V i
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro m n
      rfl)

/-- Symmetry of the actual tensor sheaf in Definition 6.1, descended
from sectionwise tensor symmetry, with no additional premise. -/
def tensorModuleComm (M N : X.Modules) : tensorModule M N ≅ tensorModule N M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (tensorPresheafComm M N)

/-- Sheafification of an actual module sheaf recovers that sheaf via the
counit. Its isomorphism property follows from full faithfulness of inclusion. -/
def moduleSheafificationIso (M : X.Modules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj M.val ≅ M :=
  asIso ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).counit.app M)

/-- The sheafification counit cancels the sheafification unit on every
section of an actual sheaf, by the adjunction triangle identity. -/
theorem moduleSheafificationIso_unit (M : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) :
    (moduleSheafificationIso M).hom.val.app U
      ((((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
        M.val).app U) m) = m := by
  exact congr($((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).right_triangle_components M).app U m)

/-- The actual tensor left unit isomorphism for Definition 6.1. It is
the sheafification of sectionwise scalar multiplication followed by the counit. -/
def tensorModuleLeftUnit (M : X.Modules) : tensorModule (unitModule X) M ≅ M := by
  letI := PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (@MonoidalCategory.leftUnitor X.PresheafOfModules inferInstance
      (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf)) M.val) ≪≫
        moduleSheafificationIso M

/-- The actual tensor right unit isomorphism for Definition 6.1, obtained
from sectionwise scalar multiplication and the sheafification counit. -/
def tensorModuleRightUnit (M : X.Modules) : tensorModule M (unitModule X) ≅ M := by
  letI := PresheafOfModules.monoidalCategory (R := X.presheaf)
  exact (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
    (@MonoidalCategory.rightUnitor X.PresheafOfModules inferInstance
      (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf)) M.val) ≪≫
        moduleSheafificationIso M

/-- The left unit isomorphism acts on pure generators by scalar
multiplication. This is the computation API for nullary inputs of (6.1). -/
theorem tensorModuleLeftUnit_pure (M : X.Modules) (U : X.Opensᵒᵖ)
    (r : X.presheaf.obj U) (m : M.val.obj U) :
    (tensorModuleLeftUnit M).hom.val.app U
      (tensorModulePure (unitModule X) M U r m) = r • m := by
  let e := @MonoidalCategory.leftUnitor X.PresheafOfModules inferInstance
    (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf)) M.val
  have h := congr($((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).unit.naturality e.hom).app U (r ⊗ₜ[X.presheaf.obj U] m))
  change (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    M.val).app U) (r • m) =
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map e.hom).val.app U
        (tensorModulePure (unitModule X) M U r m) at h
  change (moduleSheafificationIso M).hom.val.app U
    (((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map e.hom).val.app U
      (tensorModulePure (unitModule X) M U r m)) = r • m
  rw [← h]
  exact moduleSheafificationIso_unit M U (r • m)

/-- The right unit isomorphism acts on pure generators by scalar
multiplication. This supplies the symmetric nullary-input computation. -/
theorem tensorModuleRightUnit_pure (M : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (r : X.presheaf.obj U) :
    (tensorModuleRightUnit M).hom.val.app U
      (tensorModulePure M (unitModule X) U m r) = r • m := by
  let e := @MonoidalCategory.rightUnitor X.PresheafOfModules inferInstance
    (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf)) M.val
  have h := congr($((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).unit.naturality e.hom).app U (m ⊗ₜ[X.presheaf.obj U] r))
  change (((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
    M.val).app U) (r • m) =
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map e.hom).val.app U
        (tensorModulePure M (unitModule X) U m r) at h
  change (moduleSheafificationIso M).hom.val.app U
    (((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map e.hom).val.app U
      (tensorModulePure M (unitModule X) U m r)) = r • m
  rw [← h]
  exact moduleSheafificationIso_unit M U (r • m)

/-- Naturality of sheafification generators under a tensor morphism.
This is the computation API for tensoring interpreted expressions. -/
theorem tensorModuleMap_pure {M M' N N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) :
    (tensorModuleMap f g).val.app U (tensorModulePure M N U m n) =
      tensorModulePure M' N' U (f.val.app U m) (g.val.app U n) := by
  exact congr($((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).unit.naturality
    (PresheafOfModules.Monoidal.tensorHom f.val g.val)).app U (m ⊗ₜ[X.presheaf.obj U] n)).symm

/-- The actual symmetry swaps pure section generators, as required by
the `swap` expression of Definition 6.1. -/
theorem tensorModuleComm_pure (M N : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) :
    (tensorModuleComm M N).hom.val.app U (tensorModulePure M N U m n) =
      tensorModulePure N M U n m := by
  exact congr($((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).unit.naturality
    (tensorPresheafComm M N).hom).app U (m ⊗ₜ[X.presheaf.obj U] n)).symm

/-- Maps from the actual tensor are determined by pure section generators
on every open. This API avoids unfolding sheafification in expression proofs. -/
theorem tensorModule_hom_ext_pure {M N K : X.Modules}
    {f g : tensorModule M N ⟶ K}
    (h : ∀ (U : X.Opensᵒᵖ) (m : M.val.obj U) (n : N.val.obj U),
      f.val.app U (tensorModulePure M N U m n) =
        g.val.app U (tensorModulePure M N U m n)) : f = g := by
  apply tensorModule_hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  exact h U m n

/-- Symmetry is natural in the actual sheaf morphisms, supplying the
structural `swap` compatibility used by linear expression interpretation. -/
theorem tensorModuleComm_naturality {M M' N N' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') :
    tensorModuleMap f g ≫ (tensorModuleComm M' N').hom =
      (tensorModuleComm M N).hom ≫ tensorModuleMap g f := by
  apply tensorModule_hom_ext_pure
  intro U m n
  change (tensorModuleComm M' N').hom.val.app U
    ((tensorModuleMap f g).val.app U (tensorModulePure M N U m n)) =
      (tensorModuleMap g f).val.app U
        ((tensorModuleComm M N).hom.val.app U (tensorModulePure M N U m n))
  rw [tensorModuleMap_pure, tensorModuleComm_pure, tensorModuleComm_pure,
    tensorModuleMap_pure]


/-- Currying a sectionwise tensor operation in an arbitrary presheaf
factor produces a local linear family. This supports sheafification coherence. -/
private def presheafCurryLocal (P : X.PresheafOfModules) (M N : X.Modules)
    (g : PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val ⟶ N.val)
    (U : X.Opens) (p : P.obj (.op U)) : (moduleHom M N).val.obj (.op U) :=
  ⟨fun V =>
    { toFun := fun m => g.app (.op V.left) (P.map V.hom.op p ⊗ₜ[X.presheaf.obj (.op V.left)] m)
      map_add' := by intros; rw [TensorProduct.tmul_add, map_add]
      map_smul' := by
        intro r m
        rw [TensorProduct.tmul_smul]
        exact (g.app _).hom.map_smul r _ }, by
    intro V W i m
    change N.val.map i.left.op (g.app _ (_ ⊗ₜ[X.presheaf.obj (.op V.left)] m)) = _
    erw [← PresheafOfModules.naturality_apply g i.left.op]
    erw [PresheafOfModules.Monoidal.tensorObj_map_tmul]
    apply congrArg (fun p' : P.obj (.op W.left) =>
      g.app (.op W.left) (p' ⊗ₜ[X.presheaf.obj (.op W.left)] M.presheaf.map i.left.op m))
    exact (P.map_comp_apply V.hom.op i.left.op p).symm.trans
      (by rw [← op_comp, CategoryTheory.Over.w i]; rfl)⟩

/-- The local-Hom curry map for an arbitrary presheaf external factor.
Only the target is required to be a sheaf. -/
private def presheafCurryMap (P : X.PresheafOfModules) (M N : X.Modules)
    (g : PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val ⟶ N.val) :
    P ⟶ (moduleHom M N).val where
  app U := ModuleCat.ofHom
    { toFun := presheafCurryLocal P M N g U.unop
      map_add' := by
        intro p q
        apply Subtype.ext
        funext V
        ext m
        change g.app (.op V.left)
            (P.map V.hom.op (p + q) ⊗ₜ[X.presheaf.obj (.op V.left)] m) =
          g.app (.op V.left) (P.map V.hom.op p ⊗ₜ[X.presheaf.obj (.op V.left)] m) +
          g.app (.op V.left) (P.map V.hom.op q ⊗ₜ[X.presheaf.obj (.op V.left)] m)
        rw [map_add, TensorProduct.add_tmul, map_add]
      map_smul' := by
        intro r p
        apply Subtype.ext
        funext V
        ext m
        change g.app (.op V.left)
            (P.map V.hom.op (r • p) ⊗ₜ[X.presheaf.obj (.op V.left)] m) =
          X.presheaf.map V.hom.op r •
            g.app (.op V.left) (P.map V.hom.op p ⊗ₜ[X.presheaf.obj (.op V.left)] m)
        rw [P.map_smul]
        let rV : X.presheaf.obj (.op V.left) := X.presheaf.map V.hom.op r
        change g.app (.op V.left)
          ((rV • P.map V.hom.op p) ⊗ₜ[X.presheaf.obj (.op V.left)] m) =
            rV • g.app (.op V.left) (P.map V.hom.op p ⊗ₜ[X.presheaf.obj (.op V.left)] m)
        rw [← TensorProduct.smul_tmul']
        exact (g.app _).hom.map_smul _ _ }
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext W
    ext m
    change g.app (.op W.left)
        (P.map W.hom.op (P.map i p) ⊗ₜ[X.presheaf.obj (.op W.left)] m) =
      g.app (.op W.left) (P.map (W.hom ≫ i.unop).op p ⊗ₜ[X.presheaf.obj (.op W.left)] m)
    apply congrArg (fun p' : P.obj (.op W.left) =>
      g.app (.op W.left) (p' ⊗ₜ[X.presheaf.obj (.op W.left)] m))
    exact (P.map_comp_apply i W.hom.op p).symm

/-- Evaluation uncurries a local-Hom-valued map with arbitrary presheaf
source. Its naturality uses the existing local-Hom restriction API. -/
private def presheafUncurryMap (P : X.PresheafOfModules) (M N : X.Modules)
    (b : P ⟶ (moduleHom M N).val) :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val ⟶ N.val where
  app U := ModuleCat.ofHom (TensorProduct.lift
    ((moduleHomEval M N U.unop).comp (b.app U).hom))
  naturality {U V} i := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p m
    change moduleHomEval M N V.unop (b.app V (P.map i p)) (M.val.map i m) =
      N.val.map i (moduleHomEval M N U.unop (b.app U p) m)
    rw [PresheafOfModules.naturality_apply b i]
    exact moduleHomEval_restrict M N i.unop (b.app U p) m

/-- The tensor-Hom universal property with an arbitrary external
presheaf factor. It proves the tensor compatibility of sheafification. -/
private def presheafTensorHomEquiv (P : X.PresheafOfModules) (M N : X.Modules) :
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val ⟶ N.val) ≃
      (P ⟶ (moduleHom M N).val) where
  toFun := presheafCurryMap P M N
  invFun := presheafUncurryMap P M N
  left_inv g := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro p m
    change g.app U (P.map (𝟙 U.unop).op p ⊗ₜ[X.presheaf.obj U] m) = _
    rw [op_id, P.map_id]
    rfl
  right_inv b := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply Subtype.ext
    funext V
    ext m
    change moduleHomEval M N V.left
      (b.app (.op V.left) (P.map V.hom.op p)) m = _
    exact congrArg (fun a => moduleHomEval M N V.left a m)
      (PresheafOfModules.naturality_apply b V.hom.op p)


/-- Currying is natural in an arbitrary presheaf external factor. -/
private theorem presheafCurryMap_precomp (P Q : X.PresheafOfModules)
    (M N : X.Modules) (f : P ⟶ Q)
    (g : PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) Q M.val ⟶ N.val) :
    presheafCurryMap P M N (PresheafOfModules.Monoidal.tensorHom f (𝟙 M.val) ≫ g) =
      f ≫ presheafCurryMap Q M N g := by
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  apply Subtype.ext
  funext V
  ext m
  change g.app (.op V.left)
      (f.app (.op V.left) (P.map V.hom.op p) ⊗ₜ[X.presheaf.obj (.op V.left)] m) =
    g.app (.op V.left)
      (Q.map V.hom.op (f.app U p) ⊗ₜ[X.presheaf.obj (.op V.left)] m)
  exact congrArg (fun q : Q.obj (.op V.left) =>
    g.app (.op V.left) (q ⊗ₜ[X.presheaf.obj (.op V.left)] m))
      (PresheafOfModules.naturality_apply f V.hom.op p)

/-- The comparison that sheafifies an external tensor factor. It tensors
with the actual sheafification unit before applying sheafification. -/
private def sheafifyTensorMap (P : X.PresheafOfModules) (M : X.Modules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val) ⟶
      tensorModule ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P) M :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
    (PresheafOfModules.Monoidal.tensorHom
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app P)
      (𝟙 M.val))

/-- Sheafifying one external factor does not change the sheafified tensor.
The proof uses local tensor-Hom representation and the sheafification
universal property, so it applies without quasi-coherence assumptions. -/
private theorem sheafifyTensorMap_isIso (P : X.PresheafOfModules) (M : X.Modules) :
    IsIso (sheafifyTensorMap P M) := by
  apply isIso_of_coyoneda_map_bijective
  intro K
  let S := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)
  let E₁ : (tensorModule (S.obj P) M ⟶ K) ≃ (P ⟶ (moduleHom M K).val) :=
    (moduleHomHomEquiv M K (S.obj P)).trans
      (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val))
  let E₂ : (S.obj (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val) ⟶ K) ≃
      (P ⟶ (moduleHom M K).val) :=
    (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)).trans
      (presheafTensorHomEquiv P M K)
  have compat (g : tensorModule (S.obj P) M ⟶ K) :
      E₂ (sheafifyTensorMap P M ≫ g) = E₁ g := by
    have h := (PresheafOfModules.sheafificationAdjunction
      (𝟙 X.ringCatSheaf.val)).homEquiv_naturality_left
        (PresheafOfModules.Monoidal.tensorHom
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 X.ringCatSheaf.val)).unit.app P) (𝟙 M.val)) g
    change PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)
        (sheafifyTensorMap P M ≫ g) = _ at h
    change presheafCurryMap P M K
      (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)
        (sheafifyTensorMap P M ≫ g)) = _
    rw [h, presheafCurryMap_precomp]
    rfl
  have equal : (fun g => sheafifyTensorMap P M ≫ g) = E₂.symm ∘ E₁ := by
    funext g
    exact E₂.injective ((compat g).trans (E₂.apply_symm_apply (E₁ g)).symm)
  change Function.Bijective (fun g => sheafifyTensorMap P M ≫ g)
  rw [equal]
  exact E₂.symm.bijective.comp E₁.bijective

/-- The canonical compatibility of sheafification with a tensor factor.
This is the comparison used to construct actual associativity. -/
private def sheafifyTensorIso (P : X.PresheafOfModules) (M : X.Modules) :
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj
      (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val) ≅
      tensorModule ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P) M := by
  letI := sheafifyTensorMap_isIso P M
  exact asIso (sheafifyTensorMap P M)


/-- The sheafification unit on a section of an arbitrary module presheaf. -/
private abbrev sheafifySection (P : X.PresheafOfModules) (U : X.Opensᵒᵖ)
    (p : P.obj U) :
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P).val.obj U :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app P).app U p

/-- The section computation of a sheafified presheaf morphism. -/
private theorem sheafificationMap_section {P Q : X.PresheafOfModules} (f : P ⟶ Q)
    (U : X.Opensᵒᵖ) (p : P.obj U) :
    ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map f).val.app U
      (sheafifySection P U p) = sheafifySection Q U (f.app U p) := by
  exact congr($((PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.val)).unit.naturality f).app U p).symm

/-- The tensor/sheafification comparison preserves pure section generators. -/
private theorem sheafifyTensorIso_section (P : X.PresheafOfModules) (M : X.Modules)
    (U : X.Opensᵒᵖ) (p : P.obj U) (m : M.val.obj U) :
    (sheafifyTensorIso P M).hom.val.app U
      (sheafifySection (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val)
        U (p ⊗ₜ[X.presheaf.obj U] m)) =
      tensorModulePure ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P)
        M U (sheafifySection P U p) m := by
  exact sheafificationMap_section
    (PresheafOfModules.Monoidal.tensorHom
      ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app P)
      (𝟙 M.val)) U (p ⊗ₜ[X.presheaf.obj U] m)

/-- The inverse tensor/sheafification comparison on section generators. -/
private theorem sheafifyTensorIso_inv_section (P : X.PresheafOfModules) (M : X.Modules)
    (U : X.Opensᵒᵖ) (p : P.obj U) (m : M.val.obj U) :
    (sheafifyTensorIso P M).inv.val.app U
      (tensorModulePure ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).obj P)
        M U (sheafifySection P U p) m) =
      sheafifySection (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val)
        U (p ⊗ₜ[X.presheaf.obj U] m) := by
  rw [← sheafifyTensorIso_section P M U p m]
  exact congr($((sheafifyTensorIso P M).hom_inv_id).val.app U
    (sheafifySection (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P M.val)
      U (p ⊗ₜ[X.presheaf.obj U] m)))

/-- Sectionwise commutativity for arbitrary module presheaves. -/
private def presheafCommIso (P Q : X.PresheafOfModules) :
    PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) P Q ≅
      PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) Q P :=
  PresheafOfModules.isoMk
    (fun U => (TensorProduct.comm (X.presheaf.obj U) (P.obj U) (Q.obj U)).toModuleIso)
    (by
      intro U V i
      apply ModuleCat.MonoidalCategory.tensor_ext
      intro p q
      rfl)

/-- The actual sheaf-tensor associator of Definition 6.1. Sheafification
commutes with each external tensor factor by the local tensor-Hom
universal property; no quasi-coherence or conclusion certificate is assumed. -/
def tensorModuleAssoc (M N P : X.Modules) :
    tensorModule (tensorModule M N) P ≅ tensorModule M (tensorModule N P) :=
  (sheafifyTensorIso (tensorPresheaf M N) P).symm ≪≫
    (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).mapIso
      (@MonoidalCategory.associator X.PresheafOfModules inferInstance
        (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf)) M.val N.val P.val ≪≫
          presheafCommIso M.val (tensorPresheaf N P)) ≪≫
    sheafifyTensorIso (tensorPresheaf N P) M ≪≫
    tensorModuleComm (tensorModule N P) M

/-- The actual associator reassociates nested pure section generators.
This is the public computation used by the `associate` expression. -/
theorem tensorModuleAssoc_pure (M N P : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) (p : P.val.obj U) :
    (tensorModuleAssoc M N P).hom.val.app U
      (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p) =
      tensorModulePure M (tensorModule N P) U m (tensorModulePure N P U n p) := by
  change (tensorModuleComm (tensorModule N P) M).hom.val.app U
    ((sheafifyTensorIso (tensorPresheaf N P) M).hom.val.app U
      (((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.val)).map
        ((@MonoidalCategory.associator X.PresheafOfModules inferInstance
          (PresheafOfModules.monoidalCategoryStruct (R := X.presheaf)) M.val N.val P.val ≪≫
            presheafCommIso M.val (tensorPresheaf N P)).hom)).val.app U
        ((sheafifyTensorIso (tensorPresheaf M N) P).inv.val.app U
          (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p)))) = _
  erw [sheafifyTensorIso_inv_section (tensorPresheaf M N) P U
    (m ⊗ₜ[X.presheaf.obj U] n) p, sheafificationMap_section]
  change (tensorModuleComm (tensorModule N P) M).hom.val.app U
    ((sheafifyTensorIso (tensorPresheaf N P) M).hom.val.app U
      (sheafifySection (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf)
        (tensorPresheaf N P) M.val) U ((n ⊗ₜ[X.presheaf.obj U] p) ⊗ₜ[X.presheaf.obj U] m))) = _
  rw [sheafifyTensorIso_section]
  change (tensorModuleComm (tensorModule N P) M).hom.val.app U
    (tensorModulePure (tensorModule N P) M U (tensorModulePure N P U n p) m) = _
  exact tensorModuleComm_pure (tensorModule N P) M U (tensorModulePure N P U n p) m

/-- The inverse actual associator unpacks nested pure section generators,
providing the computation for `associateInv` expressions. -/
theorem tensorModuleAssoc_inv_pure (M N P : X.Modules) (U : X.Opensᵒᵖ)
    (m : M.val.obj U) (n : N.val.obj U) (p : P.val.obj U) :
    (tensorModuleAssoc M N P).inv.val.app U
      (tensorModulePure M (tensorModule N P) U m (tensorModulePure N P U n p)) =
      tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p := by
  rw [← tensorModuleAssoc_pure M N P U m n p]
  exact congr($((tensorModuleAssoc M N P).hom_inv_id).val.app U
    (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p))


/-- Pure tensor generators commute with restriction to a smaller open.
This supplies the local computation used for nested tensor extensionality. -/
theorem tensorModulePure_restrict (M N : X.Modules) {U V : X.Opensᵒᵖ}
    (i : U ⟶ V) (m : M.val.obj U) (n : N.val.obj U) :
    (tensorModule M N).val.map i (tensorModulePure M N U m n) =
      tensorModulePure M N V (M.val.map i m) (N.val.map i n) := by
  exact (PresheafOfModules.naturality_apply
    ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.val)).unit.app
      (tensorPresheaf M N)) i (m ⊗ₜ[X.presheaf.obj U] n)).symm

/-- Morphisms from a left-associated actual triple tensor are determined
by the nested pure generators on all opens, using the local Hom sheaf. -/
theorem tensorModule_hom_ext_pure_three {M N P K : X.Modules}
    {f g : tensorModule (tensorModule M N) P ⟶ K}
    (h : ∀ (U : X.Opensᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) (p : P.val.obj U),
      f.val.app U (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p) =
        g.val.app U (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p)) :
    f = g := by
  apply (moduleHomHomEquiv P K (tensorModule M N)).injective
  apply tensorModule_hom_ext_pure
  intro U m n
  apply Subtype.ext
  funext V
  ext p
  change f.val.app (.op V.left)
      (tensorModulePure (tensorModule M N) P (.op V.left)
        ((tensorModule M N).val.map V.hom.op (tensorModulePure M N U m n)) p) =
    g.val.app (.op V.left)
      (tensorModulePure (tensorModule M N) P (.op V.left)
        ((tensorModule M N).val.map V.hom.op (tensorModulePure M N U m n)) p)
  erw [tensorModulePure_restrict M N V.hom.op m n]
  exact h (.op V.left) (M.val.map V.hom.op m) (N.val.map V.hom.op n) p

/-- The actual associator is natural in all three module-sheaf arguments.
This is the coherence equation needed by linear expression interpretation. -/
theorem tensorModuleAssoc_naturality {M M' N N' P P' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    tensorModuleMap (tensorModuleMap f g) h ≫ (tensorModuleAssoc M' N' P').hom =
      (tensorModuleAssoc M N P).hom ≫ tensorModuleMap f (tensorModuleMap g h) := by
  apply tensorModule_hom_ext_pure_three
  intro U m n p
  change (tensorModuleAssoc M' N' P').hom.val.app U
    ((tensorModuleMap (tensorModuleMap f g) h).val.app U
      (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p)) =
    (tensorModuleMap f (tensorModuleMap g h)).val.app U
      ((tensorModuleAssoc M N P).hom.val.app U
        (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p))
  rw [tensorModuleMap_pure, tensorModuleMap_pure, tensorModuleAssoc_pure,
    tensorModuleAssoc_pure, tensorModuleMap_pure, tensorModuleMap_pure]

/-- The inverse actual associator is natural in all three arguments,
so the `associateInv` expression uses the same structural compatibility. -/
theorem tensorModuleAssoc_inv_naturality {M M' N N' P P' : X.Modules}
    (f : M ⟶ M') (g : N ⟶ N') (h : P ⟶ P') :
    tensorModuleMap f (tensorModuleMap g h) ≫ (tensorModuleAssoc M' N' P').inv =
      (tensorModuleAssoc M N P).inv ≫ tensorModuleMap (tensorModuleMap f g) h := by
  apply (cancel_epi (tensorModuleAssoc M N P).hom).1
  rw [← Category.assoc, ← tensorModuleAssoc_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The actual left unit comparison is natural in the module sheaf. -/
theorem tensorModuleLeftUnit_naturality {M N : X.Modules} (f : M ⟶ N) :
    tensorModuleMap (𝟙 (unitModule X)) f ≫ (tensorModuleLeftUnit N).hom =
      (tensorModuleLeftUnit M).hom ≫ f := by
  apply tensorModule_hom_ext_pure
  intro U r m
  change (tensorModuleLeftUnit N).hom.val.app U
    ((tensorModuleMap (𝟙 (unitModule X)) f).val.app U
      (tensorModulePure (unitModule X) M U r m)) =
    f.val.app U ((tensorModuleLeftUnit M).hom.val.app U
      (tensorModulePure (unitModule X) M U r m))
  rw [tensorModuleMap_pure, tensorModuleLeftUnit_pure, tensorModuleLeftUnit_pure]
  exact ((f.val.app U).hom.map_smul r m).symm

/-- The actual right unit comparison is natural in the module sheaf. -/
theorem tensorModuleRightUnit_naturality {M N : X.Modules} (f : M ⟶ N) :
    tensorModuleMap f (𝟙 (unitModule X)) ≫ (tensorModuleRightUnit N).hom =
      (tensorModuleRightUnit M).hom ≫ f := by
  apply tensorModule_hom_ext_pure
  intro U m r
  change (tensorModuleRightUnit N).hom.val.app U
    ((tensorModuleMap f (𝟙 (unitModule X))).val.app U
      (tensorModulePure M (unitModule X) U m r)) =
    f.val.app U ((tensorModuleRightUnit M).hom.val.app U
      (tensorModulePure M (unitModule X) U m r))
  rw [tensorModuleMap_pure, tensorModuleRightUnit_pure, tensorModuleRightUnit_pure]
  exact ((f.val.app U).hom.map_smul r m).symm


/-- Morphisms from a right-associated triple tensor are determined by
nested pure section generators. This is the ext API for interpreted types. -/
theorem tensorModule_hom_ext_pure_three_right {M N P K : X.Modules}
    {f g : tensorModule M (tensorModule N P) ⟶ K}
    (h : ∀ (U : X.Opensᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) (p : P.val.obj U),
      f.val.app U (tensorModulePure M (tensorModule N P) U m (tensorModulePure N P U n p)) =
        g.val.app U (tensorModulePure M (tensorModule N P) U m (tensorModulePure N P U n p))) :
    f = g := by
  apply (cancel_epi (tensorModuleAssoc M N P).hom).1
  apply tensorModule_hom_ext_pure_three
  intro U m n p
  change f.val.app U ((tensorModuleAssoc M N P).hom.val.app U
      (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p)) =
    g.val.app U ((tensorModuleAssoc M N P).hom.val.app U
      (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p))
  rw [tensorModuleAssoc_pure]
  exact h U m n p

/-- Applying actual symmetry twice recovers the original tensor sheaf. -/
theorem tensorModuleComm_symmetry (M N : X.Modules) :
    (tensorModuleComm M N).hom ≫ (tensorModuleComm N M).hom = 𝟙 _ := by
  apply tensorModule_hom_ext_pure
  intro U m n
  change (tensorModuleComm N M).hom.val.app U
    ((tensorModuleComm M N).hom.val.app U (tensorModulePure M N U m n)) =
      tensorModulePure M N U m n
  rw [tensorModuleComm_pure, tensorModuleComm_pure]

variable {Y : Scheme.{u}}

/-- The pullback unit intertwines an actual module morphism with its
pullback on every section. This is the local API for structural expressions. -/
private theorem pullbackMap_unit_section (f : Y ⟶ X) {M N : X.Modules}
    (a : M ⟶ N) (U : X.Opensᵒᵖ) (m : M.val.obj U) :
    ((pullback f).map a).val.app ((TopologicalSpace.Opens.map f.base).op.obj U)
      (((pullbackPushforwardAdjunction f).unit.app M).val.app U m) =
      (((pullbackPushforwardAdjunction f).unit.app N).val.app U (a.val.app U m)) := by
  exact congr($((pullbackPushforwardAdjunction f).unit.naturality a).val.app U m).symm

/-- The actual pullback tensor comparison sends the pullback-unit image
of a pure generator to the pure tensor of the two unit images. -/
theorem pullbackTensorMap_unit_pure (f : Y ⟶ X) (M N : X.Modules)
    (U : X.Opensᵒᵖ) (m : M.val.obj U) (n : N.val.obj U) :
    (pullbackTensorMap f M N).val.app ((TopologicalSpace.Opens.map f.base).op.obj U)
      (((pullbackPushforwardAdjunction f).unit.app (tensorModule M N)).val.app U
        (tensorModulePure M N U m n)) =
      tensorModulePure ((pullback f).obj M) ((pullback f).obj N)
        ((TopologicalSpace.Opens.map f.base).op.obj U)
        (((pullbackPushforwardAdjunction f).unit.app M).val.app U m)
        (((pullbackPushforwardAdjunction f).unit.app N).val.app U n) :=
  pullbackTensorMap_homEquiv_app_tmul f M N U m n

/-- Symmetry of actual sheaf tensors commutes with the canonical
pullback tensor comparison for every scheme morphism. -/
theorem pullbackTensorMap_comm (f : Y ⟶ X) (M N : X.Modules) :
    pullbackTensorMap f M N ≫
        (tensorModuleComm ((pullback f).obj M) ((pullback f).obj N)).hom =
      (pullback f).map (tensorModuleComm M N).hom ≫ pullbackTensorMap f N M := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply tensorModule_hom_ext_pure
  intro U m n
  change (tensorModuleComm ((pullback f).obj M) ((pullback f).obj N)).hom.val.app
      ((TopologicalSpace.Opens.map f.base).op.obj U)
      ((pullbackTensorMap f M N).val.app ((TopologicalSpace.Opens.map f.base).op.obj U)
        (((pullbackPushforwardAdjunction f).unit.app (tensorModule M N)).val.app U
          (tensorModulePure M N U m n))) =
    (pullbackTensorMap f N M).val.app ((TopologicalSpace.Opens.map f.base).op.obj U)
      (((pullback f).map (tensorModuleComm M N).hom).val.app
        ((TopologicalSpace.Opens.map f.base).op.obj U)
        (((pullbackPushforwardAdjunction f).unit.app (tensorModule M N)).val.app U
          (tensorModulePure M N U m n)))
  rw [pullbackTensorMap_unit_pure, tensorModuleComm_pure, pullbackMap_unit_section,
    tensorModuleComm_pure, pullbackTensorMap_unit_pure]

/-- Actual associativity commutes with the canonical pullback tensor
comparison. This is the three-input coherence used by linear expressions. -/
theorem pullbackTensorMap_assoc (f : Y ⟶ X) (M N P : X.Modules) :
    pullbackTensorMap f (tensorModule M N) P ≫
        tensorModuleMap (pullbackTensorMap f M N) (𝟙 ((pullback f).obj P)) ≫
          (tensorModuleAssoc ((pullback f).obj M) ((pullback f).obj N) ((pullback f).obj P)).hom =
      (pullback f).map (tensorModuleAssoc M N P).hom ≫
        pullbackTensorMap f M (tensorModule N P) ≫
          tensorModuleMap (𝟙 ((pullback f).obj M)) (pullbackTensorMap f N P) := by
  apply ((pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply tensorModule_hom_ext_pure_three
  intro U m n p
  change (tensorModuleAssoc ((pullback f).obj M) ((pullback f).obj N)
      ((pullback f).obj P)).hom.val.app ((TopologicalSpace.Opens.map f.base).op.obj U)
      ((tensorModuleMap (pullbackTensorMap f M N) (𝟙 ((pullback f).obj P))).val.app
        ((TopologicalSpace.Opens.map f.base).op.obj U)
        ((pullbackTensorMap f (tensorModule M N) P).val.app
          ((TopologicalSpace.Opens.map f.base).op.obj U)
          (((pullbackPushforwardAdjunction f).unit.app
            (tensorModule (tensorModule M N) P)).val.app U
            (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p)))) =
    (tensorModuleMap (𝟙 ((pullback f).obj M)) (pullbackTensorMap f N P)).val.app
      ((TopologicalSpace.Opens.map f.base).op.obj U)
      ((pullbackTensorMap f M (tensorModule N P)).val.app
        ((TopologicalSpace.Opens.map f.base).op.obj U)
        (((pullback f).map (tensorModuleAssoc M N P).hom).val.app
          ((TopologicalSpace.Opens.map f.base).op.obj U)
          (((pullbackPushforwardAdjunction f).unit.app
            (tensorModule (tensorModule M N) P)).val.app U
            (tensorModulePure (tensorModule M N) P U (tensorModulePure M N U m n) p))))
  rw [pullbackTensorMap_unit_pure, tensorModuleMap_pure, pullbackTensorMap_unit_pure,
    tensorModuleAssoc_pure, pullbackMap_unit_section, tensorModuleAssoc_pure,
    pullbackTensorMap_unit_pure, tensorModuleMap_pure, pullbackTensorMap_unit_pure]
  rfl


/-- Inverse actual associativity commutes with pullback. This gives the
structural compatibility for the `associateInv` expression directly. -/
theorem pullbackTensorMap_assoc_inv (f : Y ⟶ X) (M N P : X.Modules) :
    (pullback f).map (tensorModuleAssoc M N P).inv ≫
        pullbackTensorMap f (tensorModule M N) P ≫
          tensorModuleMap (pullbackTensorMap f M N) (𝟙 ((pullback f).obj P)) =
      pullbackTensorMap f M (tensorModule N P) ≫
        tensorModuleMap (𝟙 ((pullback f).obj M)) (pullbackTensorMap f N P) ≫
          (tensorModuleAssoc ((pullback f).obj M) ((pullback f).obj N) ((pullback f).obj P)).inv := by
  apply (cancel_epi ((pullback f).map (tensorModuleAssoc M N P).hom)).1
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  have h := congrArg (fun a => a ≫
    (tensorModuleAssoc ((pullback f).obj M) ((pullback f).obj N) ((pullback f).obj P)).inv)
      (pullbackTensorMap_assoc f M N P)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h

end

end SHIGURE.SchemeDescent
