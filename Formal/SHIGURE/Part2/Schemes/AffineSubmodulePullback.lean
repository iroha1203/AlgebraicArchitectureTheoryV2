import Formal.SHIGURE.Part2.Schemes.AffineSubmoduleGluing
import Formal.SHIGURE.Part2.Schemes.AffineSubmodulePullbackSections
import Formal.SHIGURE.Part2.Schemes.AffineQuasiCoherentFiber
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Pullback of the original affine submodule sources

The affine span equations construct a map out of the full pulled-back
source. Flatness is used to prove that this map is invertible, rather than
to replace the source by its image.

## Implementation notes

The original ambient map is lifted into the target's actual section
submodules. Scalar extension computes its affine range, and affine
neighborhoods verify membership on arbitrary opens. The source object
therefore remains the native pullback. Flat tensor injectivity and the
native affine isomorphism criterion then prove invertibility.
-/

namespace SHIGURE.SchemeDescent
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules
open scoped TensorProduct
noncomputable section
universe u

/-- A map from a genuine scalar extension has the span of its original
coefficient images as range. This is the algebra API used for source pullback. -/
theorem range_eq_span_of_isBaseChange
    {R S M N Q : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module S N] [IsScalarTower R S N] [AddCommGroup Q] [Module S Q]
    (b : M →ₗ[R] N) (hb : IsBaseChange S b) (p : N →ₗ[S] Q) :
    p.range = Submodule.span S (Set.range (fun x : M => p (b x))) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine hb.inductionOn x (fun x => p x ∈ Submodule.span S (Set.range (fun y : M => p (b y))))
      ?_ ?_ ?_ ?_
    · simp
    · intro m
      exact Submodule.subset_span ⟨m, rfl⟩
    · intro s n hn
      rw [p.map_smul]
      exact Submodule.smul_mem _ s hn
    · intro x y hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    exact ⟨b m, rfl⟩

/-- Flat scalar extension preserves the injectivity of the original coefficient
map, using the actual base-change units on both source and target. -/
theorem injective_of_flat_isBaseChange
    {R S M N P Q : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    [AddCommGroup Q] [Module R Q] [Module S Q] [IsScalarTower R S Q]
    [Module.Flat R S] (b : M →ₗ[R] P) (c : N →ₗ[R] Q)
    (hb : IsBaseChange S b) (hc : IsBaseChange S c)
    (j : M →ₗ[R] N) (hj : Function.Injective j) (p : P →ₗ[S] Q)
    (comm : ∀ x, p (b x) = c (j x)) : Function.Injective p := by
  have tensorComm (z : S ⊗[R] M) :
      p (hb.equiv z) = hc.equiv ((j.baseChange S) z) := by
    induction z with
    | zero => simp
    | tmul s x => simp only [IsBaseChange.equiv_tmul, LinearMap.baseChange_tmul,
        p.map_smul, comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinj : Function.Injective (j.baseChange S) :=
    Module.Flat.lTensor_preserves_injective_linearMap j hj
  intro x y hxy
  apply hb.equiv.symm.injective
  apply hinj
  apply hc.equiv.injective
  rw [← tensorComm, ← tensorComm, hb.equiv.apply_symm_apply, hb.equiv.apply_symm_apply, hxy]

/-- Restricting a mapped section twice equals mapping its restriction to the smallest open, by
presheaf composition and naturality. -/
private theorem moduleMap_restrict_twice {Y : Scheme.{u}} {M N : Y.Modules}
    (p : M ⟶ N) {W V T : Y.Opens} (inside : V ≤ W) (lower : T ≤ V)
    (x : M.val.obj (op W)) :
    N.presheaf.map (homOfLE lower).op (N.presheaf.map (homOfLE inside).op
        (p.val.app (op W) x)) =
      p.val.app (op T) (M.presheaf.map (homOfLE (lower.trans inside)).op x) := by
  rw [← AddCommGrpCat.comp_apply, ← N.presheaf.map_comp]
  have e : (homOfLE inside).op ≫ (homOfLE lower).op =
      (homOfLE (lower.trans inside)).op := Subsingleton.elim _ _
  rw [e]
  exact (congrArg (fun m => m x)
    (p.mapPresheaf.naturality (homOfLE (lower.trans inside)).op)).symm

/-- A morphism between quasi-coherent module sheaves restricts to an isomorphism on an affine open
whenever its section map there is bijective. -/
private theorem affineRestriction_isIso_of_bijective {Y : Scheme.{u}}
    {M N : Y.Modules} (p : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N)
    (V : Y.affineOpens) (bijective : Function.Bijective (p.val.app (op V.1)).hom) :
    IsIso ((restrictFunctor V.property.fromSpec).map p) := by
  let F := restrictFunctor V.property.fromSpec
  let G := moduleSpecΓFunctor (R := Γ(Y, V.1))
  let T := tilde.functor Γ(Y, V.1)
  let q := F.map p
  letI : IsIso (F.obj M).fromTildeΓ := isIso_fromTildeΓ_iff.mpr (hM V)
  letI : IsIso (F.obj N).fromTildeΓ := isIso_fromTildeΓ_iff.mpr (hN V)
  letI : IsIso ((tilde.adjunction (R := Γ(Y, V.1))).counit.app (F.obj M)) :=
    inferInstanceAs (IsIso (F.obj M).fromTildeΓ)
  letI : IsIso ((tilde.adjunction (R := Γ(Y, V.1))).counit.app (F.obj N)) :=
    inferInstanceAs (IsIso (F.obj N).fromTildeΓ)
  letI : IsIso (p.val.app (op V.1)) := (ConcreteCategory.isIso_iff_bijective _).mpr bijective
  have equal : G.map q = (affineModuleSectionsIso V.property M).hom ≫
      p.val.app (op V.1) ≫ (affineModuleSectionsIso V.property N).inv := by
    apply (cancel_mono (affineModuleSectionsIso V.property N).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact affineModuleSectionsIso_naturality V.property p
  letI : IsIso (G.map q) := by rw [equal]; infer_instance
  letI : IsIso ((G ⋙ T).map q) := inferInstanceAs (IsIso (T.map (G.map q)))
  exact IsIso.of_isIso_fac_left ((tilde.adjunction (R := Γ(Y, V.1))).counit.naturality q).symm

/-- Factor a module-sheaf morphism through the glued submodule by retaining its section values
together with their prescribed membership proofs. -/
private def liftToAffineSubmodule {Y : Scheme.{u}} {P C : Y.Modules}
    (D : AffineSubmoduleData C) (qc : IsQuasiCoherentModule C) (p : P ⟶ C)
    (lands : ∀ (W : Y.Opens) (x : P.val.obj (op W)), p.val.app (op W) x ∈ D.sections W) :
    P ⟶ D.module qc :=
  ⟨{ app W := ModuleCat.ofHom
       { toFun := fun x => ⟨p.val.app W x, lands W.unop x⟩
         map_add' := by intro x y; apply Subtype.ext; exact (p.val.app W).hom.map_add x y
         map_smul' := by intro r x; apply Subtype.ext; exact (p.val.app W).hom.map_smul r x }
     naturality g := by
       ext x
       apply Subtype.ext
       exact congrArg (fun m => m x) (p.val.naturality g) }⟩

namespace AffineSubmoduleData
variable {X Y : Scheme.{u}} (f : Y ⟶ X) {CX : X.Modules} {CY : Y.Modules}
    (DX : AffineSubmoduleData CX) (DY : AffineSubmoduleData CY)
    (qcX : IsQuasiCoherentModule CX) (qcY : IsQuasiCoherentModule CY)
    (τ : (pullback f).obj CX ≅ CY)

/-- The original pulled-back source map into the actual ambient module. -/
def pullbackAmbientMap : (pullback f).obj (DX.module qcX) ⟶ CY :=
  (pullback f).map (DX.inclusion qcX) ≫ τ.hom

/-- The ambient pullback map reads an original source coefficient without
changing it to an image source. -/
theorem pullbackAmbientMap_unit (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) (x : (DX.module qcX).val.obj (op U.1)) :
    (DX.pullbackAmbientMap f qcX τ).val.app (op V.1)
        (affinePullbackSectionsMap f (DX.module qcX) U V inside x) =
      τ.hom.val.app (op V.1) (affinePullbackSectionsMap f CX U V inside x.1) := by
  change τ.hom.val.app (op V.1) _ = _
  exact congrArg (τ.hom.val.app (op V.1))
    (affinePullbackSectionsMap_naturality f (DX.inclusion qcX) U V inside x)

/-- On related affine opens, the ambient source map has exactly the prescribed
coefficient span as range. No flatness is required for this range calculation. -/
theorem pullbackAmbientMap_range (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    ((DX.pullbackAmbientMap f qcX τ).val.app (op V.1)).hom.range =
      Submodule.span Γ(Y, V.1)
        ((fun x : CX.val.obj (op U.1) =>
          τ.hom.val.app (op V.1) (affinePullbackSectionsMap f CX U V inside x)) ''
          (DX.submodule U : Set _)) := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Module Γ(X, U.1) (((pullback f).obj (DX.module qcX)).val.obj (op V.1)) :=
    Module.compHom _ (f.appLE U.1 V.1 inside).hom
  letI : IsScalarTower Γ(X, U.1) Γ(Y, V.1)
      (((pullback f).obj (DX.module qcX)).val.obj (op V.1)) :=
    IsScalarTower.of_compHom _ _ _
  rw [range_eq_span_of_isBaseChange
    (affinePullbackSectionsMap f (DX.module qcX) U V inside)
    (affinePullbackSections_isBaseChange f _ (DX.quasiCoherent qcX) U V inside)]
  congr 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x.1, ?_, (DX.pullbackAmbientMap_unit f qcX τ U V inside x).symm⟩
    exact (DX.sections_affine U) ▸ x.2
  · rintro ⟨x, hx, rfl⟩
    have hmem : x ∈ DX.sections U.1 := (DX.sections_affine U).symm ▸ hx
    exact ⟨⟨x, hmem⟩, DX.pullbackAmbientMap_unit f qcX τ U V inside ⟨x, hmem⟩⟩

/-- Flatness preserves injectivity of the original native source inclusion on
related affine sections. The scalar-extension comparison is derived from QC. -/
theorem pullbackAmbientMap_injective [Flat f] (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    Function.Injective ((DX.pullbackAmbientMap f qcX τ).val.app (op V.1)).hom := by
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := (f.appLE U.1 V.1 inside).hom.toAlgebra
  letI : Module.Flat Γ(X, U.1) Γ(Y, V.1) := f.flat_appLE U.property V.property inside
  letI : Module Γ(X, U.1) (((pullback f).obj (DX.module qcX)).val.obj (op V.1)) :=
    Module.compHom _ (f.appLE U.1 V.1 inside).hom
  letI : Module Γ(X, U.1) (((pullback f).obj CX).val.obj (op V.1)) :=
    Module.compHom _ (f.appLE U.1 V.1 inside).hom
  letI : IsScalarTower Γ(X, U.1) Γ(Y, V.1)
      (((pullback f).obj (DX.module qcX)).val.obj (op V.1)) := IsScalarTower.of_compHom _ _ _
  letI : IsScalarTower Γ(X, U.1) Γ(Y, V.1)
      (((pullback f).obj CX).val.obj (op V.1)) := IsScalarTower.of_compHom _ _ _
  have hpb : Function.Injective (((pullback f).map (DX.inclusion qcX)).val.app (op V.1)).hom :=
    injective_of_flat_isBaseChange
      (affinePullbackSectionsMap f (DX.module qcX) U V inside)
      (affinePullbackSectionsMap f CX U V inside)
      (affinePullbackSections_isBaseChange f _ (DX.quasiCoherent qcX) U V inside)
      (affinePullbackSections_isBaseChange f CX qcX U V inside)
      ((DX.inclusion qcX).val.app (op U.1)).hom Subtype.val_injective
      (((pullback f).map (DX.inclusion qcX)).val.app (op V.1)).hom
      (affinePullbackSectionsMap_naturality f (DX.inclusion qcX) U V inside)
  have htau : Function.Injective (τ.hom.val.app (op V.1)).hom :=
    ((ConcreteCategory.isIso_iff_bijective (τ.hom.app V.1)).mp inferInstance).injective
  exact htau.comp hpb

variable (baseChange : ∀ (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1),
    DY.submodule V = Submodule.span Γ(Y, V.1)
      ((fun x : CX.val.obj (op U.1) =>
        τ.hom.val.app (op V.1) (affinePullbackSectionsMap f CX U V inside x)) ''
        (DX.submodule U : Set _)))

include baseChange in
/-- The affine base-change image identity places every pulled-back source section in the target
affine submodule. -/
private theorem pullbackAmbientMap_affine_mem (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1)
    (x : ((pullback f).obj (DX.module qcX)).val.obj (op V.1)) :
    (DX.pullbackAmbientMap f qcX τ).val.app (op V.1) x ∈ DY.submodule V := by
  rw [baseChange U V inside, ← DX.pullbackAmbientMap_range f qcX τ U V inside]
  exact ⟨x, rfl⟩

include qcY baseChange in
/-- Local affine base-change membership implies membership in the glued target submodule on every
open, by affine neighborhoods and local membership. -/
private theorem pullbackAmbientMap_mem_sections (W : Y.Opens)
    (x : ((pullback f).obj (DX.module qcX)).val.obj (op W)) :
    (DX.pullbackAmbientMap f qcX τ).val.app (op W) x ∈ DY.sections W := by
  apply (DY.mem_sections_iff W _).2
  intro V inside
  apply DY.mem_of_locally_mem qcY V
  intro y
  have hy : f y.1 ∈ ⨆ U : X.affineOpens, U.1 := by
    rw [iSup_affineOpens_eq_top]
    trivial
  obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp hy
  obtain ⟨_, ⟨T, hT, rfl⟩, hyT, hTin⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open
      (show y.1 ∈ V.1 ⊓ f ⁻¹ᵁ U.1 from ⟨y.property, hyU⟩) (V.1 ⊓ f ⁻¹ᵁ U.1).isOpen
  have hTV : T ≤ V.1 := hTin.trans inf_le_left
  have hTU : T ≤ f ⁻¹ᵁ U.1 := hTin.trans inf_le_right
  refine ⟨⟨T, hT⟩, hTV, hyT, ?_⟩
  change CY.presheaf.map (homOfLE hTV).op
    (CY.presheaf.map (homOfLE inside).op
      ((DX.pullbackAmbientMap f qcX τ).val.app (op W) x)) ∈ DY.submodule ⟨T, hT⟩
  rw [moduleMap_restrict_twice]
  exact DX.pullbackAmbientMap_affine_mem f DY qcX τ baseChange U ⟨T, hT⟩ hTU _

/-- The actual map out of the full pulled-back source. The local span equations
are used to prove membership in the target submodule sheaf. -/
def pullbackMap : (pullback f).obj (DX.module qcX) ⟶ DY.module qcY :=
  liftToAffineSubmodule DY qcY (DX.pullbackAmbientMap f qcX τ)
    (DX.pullbackAmbientMap_mem_sections f DY qcX qcY τ baseChange)

/-- The comparison retains the original pulled-back source inclusion. -/
theorem pullbackMap_inclusion :
    DX.pullbackMap f DY qcX qcY τ baseChange ≫ DY.inclusion qcY =
      (pullback f).map (DX.inclusion qcX) ≫ τ.hom := by
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  rfl

/-- The original inclusion square determines the constructed map uniquely. -/
theorem pullbackMap_unique
    (m : (pullback f).obj (DX.module qcX) ⟶ DY.module qcY)
    (square : m ≫ DY.inclusion qcY = (pullback f).map (DX.inclusion qcX) ≫ τ.hom) :
    m = DX.pullbackMap f DY qcX qcY τ baseChange := by
  apply (cancel_mono (DY.inclusion qcY)).1
  exact square.trans (DX.pullbackMap_inclusion f DY qcX qcY τ baseChange).symm

/-- Flatness makes the constructed comparison bijective on related affine
sections. Surjectivity comes from the original span equation. -/
theorem pullbackMap_affine_bijective [Flat f] (U : X.affineOpens) (V : Y.affineOpens)
    (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    Function.Bijective ((DX.pullbackMap f DY qcX qcY τ baseChange).val.app (op V.1)).hom := by
  constructor
  · intro x y hxy
    apply DX.pullbackAmbientMap_injective f qcX τ U V inside
    exact congrArg Subtype.val hxy
  · intro y
    have hy : y.1 ∈ DY.submodule V := (DY.sections_affine V) ▸ y.2
    have hrange : y.1 ∈ ((DX.pullbackAmbientMap f qcX τ).val.app (op V.1)).hom.range := by
      rw [DX.pullbackAmbientMap_range f qcX τ U V inside, ← baseChange U V inside]
      exact hy
    obtain ⟨x, hx⟩ := hrange
    exact ⟨x, Subtype.ext hx⟩

/-- Native flat pullback recovers the original target source module. -/
theorem pullbackMap_isIso [Flat f] : IsIso (DX.pullbackMap f DY qcX qcY τ baseChange) := by
  apply moduleMap_isIso_of_affineNeighborhoods
  intro y
  have hy : f y ∈ ⨆ U : X.affineOpens, U.1 := by rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyU (f ⁻¹ᵁ U.1).isOpen
  refine ⟨⟨V, hV⟩, hyV, ?_⟩
  exact affineRestriction_isIso_of_bijective _
    (IsQuasiCoherentModule.pullback (DX.quasiCoherent qcX)) (DY.quasiCoherent qcY)
    ⟨V, hV⟩ (DX.pullbackMap_affine_bijective f DY qcX qcY τ baseChange U ⟨V, hV⟩ inside)

/-- The flat comparison is the isomorphism of the constructed native source map. -/
def pullbackIso [Flat f] : (pullback f).obj (DX.module qcX) ≅ DY.module qcY :=
  letI := DX.pullbackMap_isIso f DY qcX qcY τ baseChange
  asIso (DX.pullbackMap f DY qcX qcY τ baseChange)

/-- The flat isomorphism has the already constructed comparison as its hom. -/
theorem pullbackIso_hom [Flat f] :
    (DX.pullbackIso f DY qcX qcY τ baseChange).hom =
      DX.pullbackMap f DY qcX qcY τ baseChange := rfl

end AffineSubmoduleData
end
end SHIGURE.SchemeDescent
