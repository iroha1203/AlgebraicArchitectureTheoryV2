import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeLocalization
import Formal.SHIGURE.Part2.Schemes.AffineSubmoduleGluing
import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeAffineOpens

/-! # Affine sections of the actual symmetric degree sheaf

For Proposition 7.9(3), the sheafification unit identifies the intrinsic
symmetric degree on every affine open with sections of the actual degree
sheaf. Projectivity is derived from finite local freeness of the original
module sheaf, and is never assumed on global sections of a general scheme.

## Implementation notes

The existing affine-submodule gluing theorem is applied inside the actual
symmetric algebra sheaf. Canonical degree localization supplies its
principal-span condition. Comparison on affine opens makes the degree
presheaf locally isomorphic to this quasi-coherent glued submodule. Thus
its original module sheafification, including its original unit and
inclusion, recovers the same sheaf.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TopologicalSpace
open SHIGURE.CoefficientDescent

variable {X : Scheme.{u}}

/-- Finite local freeness of a sheaf gives finite projective actual
coefficients on every affine open, using its existing tilde presentation. -/
theorem symmetricDegree_affine_coefficients (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) :
    FiniteLocallyFree Γ(X, U.1) (M.val.obj (op U.1)) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM U
  exact finiteLocallyFree_of_moduleIso (affinePresentationSectionsIso U.property M N e) hN

/-- For a finite locally free input, localization on principal opens supplies the gluing condition
for degree sections in Proposition 7.9(3). -/
private theorem degreeRestriction_localizes (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (r : Γ(X, U.1)) (n : ℕ) :
    IsLocalizedModule (.powers r)
      ((symmetricDegreePresheaf M n).map (homOfLE (X.basicOpen_le r)).op).hom := by
  let V := X.basicOpen r
  let i : op U.1 ⟶ op V := (homOfLE (X.basicOpen_le r)).op
  let R := Γ(X, U.1)
  let A := Γ(X, V)
  let φ : R →+* A := (X.presheaf.map i).hom
  letI : Algebra R A := φ.toAlgebra
  letI : Module R (M.val.obj (op V)) := Module.compHom _ φ
  letI : IsScalarTower R A (M.val.obj (op V)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f : M.val.obj (op U.1) →ₗ[R] M.val.obj (op V) := (M.val.map i).hom
  letI : IsLocalization.Away r A := U.property.isLocalization_basicOpen r
  letI : IsLocalizedModule (.powers r) f :=
    affineSections_localize U.property M (hM.quasiCoherent U) r
  letI : Module.Projective R (M.val.obj (op U.1)) :=
    (finiteLocallyFree_iff_finite_projective.mp (symmetricDegree_affine_coefficients M hM U)).2
  have equal : (SHIGURE.symmetricLocalizedModuleMap A (M.val.obj (op U.1)) f).toRingHom =
      ((SymmetricAlgebraSheaf.presheaf M).map i).hom := by
    apply SymmetricAlgebraSheaf.ringHom_ext
    · intro a
      exact ((SHIGURE.symmetricLocalizedModuleMap A (M.val.obj (op U.1)) f).commutes a).trans
        (SymmetricAlgebraSheaf.presheaf_map_algebraMap M i a).symm
    · intro m
      exact (SHIGURE.symmetricLocalizedModuleMap_ι A (M.val.obj (op U.1)) f m).trans
        (SymmetricAlgebraSheaf.presheaf_map_ι M i m).symm
  have maps : ((symmetricDegreePresheaf M n).map i).hom =
      degreePieceLocalizedModuleMap (A := A) f n := by
    ext x
    apply Subtype.ext
    exact (congrArg (fun g => g x.val) equal).symm
  rw [maps]
  exact isLocalizedModule_intrinsicDegreePiece (.powers r) f n

/-- Use the underlying module of the symmetric algebra sheaf to contain the affine degree images of
Proposition 7.9(3). -/
private abbrev degreeAmbient (M : X.Modules) : X.Modules :=
  algebraUnderlyingModule (SymmetricAlgebraSheaf.algebra M)

/-- For a finite locally free module, collect the degree inclusion ranges and their localization
laws for gluing in Proposition 7.9(3). -/
private def degreeAffineData (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    AffineSubmoduleData (degreeAmbient M) where
  submodule U := LinearMap.range ((symmetricDegreePresheafInclusion M n).app (op U.1)).hom
  restriction U V inside x hx := by
    obtain ⟨t, rfl⟩ := hx
    refine ⟨(symmetricDegreePresheaf M n).map (homOfLE inside).op t, ?_⟩
    exact (PresheafOfModules.naturality_apply
      (symmetricDegreePresheafInclusion M n) (homOfLE inside).op t)
  principal U r := by
    let V := X.affineBasicOpen r
    let i : op U.1 ⟶ op V.1 := (homOfLE (X.basicOpen_le r)).op
    let R := Γ(X, U.1)
    let A := Γ(X, V.1)
    let φ : R →+* A := (X.presheaf.map i).hom
    letI : Algebra R A := φ.toAlgebra
    letI : IsLocalization.Away r A := U.property.isLocalization_basicOpen r
    let l := ((symmetricDegreePresheaf M n).map i).hom
    letI : IsLocalizedModule (.powers r) l := degreeRestriction_localizes M hM U r n
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨l t, (PresheafOfModules.naturality_apply
        (symmetricDegreePresheafInclusion M n) i t)⟩
    · rintro _ ⟨z, rfl⟩
      obtain ⟨⟨t, s⟩, hs⟩ := IsLocalizedModule.surj (.powers r) l z
      apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units A s)).mp
      have hz : algebraMap R A s.val •
          (symmetricDegreePresheafInclusion M n).app (op V.1) z =
          (degreeAmbient M).val.map i
            ((symmetricDegreePresheafInclusion M n).app (op U.1) t) := by
        have hs' : algebraMap R A s.val • z = l t := hs
        rw [← map_smul, hs']
        exact PresheafOfModules.naturality_apply (symmetricDegreePresheafInclusion M n) i t
      rw [hz]
      exact Submodule.subset_span ⟨_, ⟨t, rfl⟩, rfl⟩

/-- Quasi-coherence from finite local freeness lets the affine degree images glue inside the
symmetric algebra in Proposition 7.9(3). -/
private def degreeGlued (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) (n : ℕ) : X.Modules :=
  (degreeAffineData M hM n).module (SymmetricAlgebraSheaf.isQuasiCoherent_algebra M hM.quasiCoherent)

/-- Naturality of the degree inclusion puts every restricted section in its affine image, defining
the comparison of Proposition 7.9(3). -/
private def degreeToGlued (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    symmetricDegreePresheaf M n ⟶ (degreeGlued M hM n).val where
  app U := ModuleCat.ofHom {
    toFun x := ⟨(symmetricDegreePresheafInclusion M n).app U x, fun V inside =>
      ⟨(symmetricDegreePresheaf M n).map (homOfLE inside).op x,
        (PresheafOfModules.naturality_apply
          (symmetricDegreePresheafInclusion M n) (homOfLE inside).op x)⟩⟩
    map_add' x y := Subtype.ext (map_add _ _ _)
    map_smul' r x := Subtype.ext (map_smul _ _ _) }
  naturality {U V} i := by
    ext x
    apply Subtype.ext
    exact PresheafOfModules.naturality_apply (symmetricDegreePresheafInclusion M n) i x

/-- On an affine, finite local freeness gives injectivity and the range description gives
surjectivity for the degree comparison of Proposition 7.9(3). -/
private theorem degreeToGlued_affine_bijective (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ) (U : X.affineOpens) :
    Function.Bijective ((degreeToGlued M hM n).app (op U.1)) := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra M).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra M).hom.val.app (op U.1)).hom.toAlgebra
  constructor
  · intro x y h
    apply Subtype.ext
    apply (SymmetricAlgebraSheaf.affineSectionIso M hM.quasiCoherent U).injective
    exact congrArg Subtype.val h
  · intro z
    have hz := z.property
    change z.val ∈ (degreeAffineData M hM n).sections U.1 at hz
    have hz' : z.val ∈ (degreeAffineData M hM n).submodule U :=
      ((degreeAffineData M hM n).sections_affine U).le hz
    obtain ⟨t, ht⟩ := hz'
    exact ⟨t, Subtype.ext ht⟩

/-- Pass the degree comparison for a finite locally free module to additive presheaves for the local
tests in Proposition 7.9(3). -/
private def degreeToGluedAdd (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :=
  (PresheafOfModules.toPresheaf _).map (degreeToGlued M hM n)

/-- Injectivity on the affine basis detects local equality of degree sections for the sheafification
argument in Proposition 7.9(3). -/
private instance degreeToGlued_locallyInjective (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) (degreeToGluedAdd M hM n) where
  equalizerSieve_mem {U} x y h := by
    intro p hp
    obtain ⟨_, ⟨V, hV, rfl⟩, hpV, inside⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hp U.unop.2
    refine ⟨V, homOfLE inside, ?_, hpV⟩
    apply (degreeToGlued_affine_bijective M hM n ⟨V, hV⟩).injective
    exact ((degreeToGluedAdd M hM n).naturality_apply (homOfLE inside).op x).trans
      ((congrArg ((degreeGlued M hM n).presheaf.map (homOfLE inside).op) h).trans
        ((degreeToGluedAdd M hM n).naturality_apply (homOfLE inside).op y).symm)

/-- Surjectivity on the affine basis supplies local lifts of glued degree sections in Proposition
7.9(3). -/
private instance degreeToGlued_locallySurjective (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) (degreeToGluedAdd M hM n) where
  imageSieve_mem {U} x := by
    intro p hp
    obtain ⟨_, ⟨V, hV, rfl⟩, hpV, inside⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hp U.2
    refine ⟨V, homOfLE inside, ?_, hpV⟩
    exact (degreeToGlued_affine_bijective M hM n ⟨V, hV⟩).surjective
      ((degreeGlued M hM n).presheaf.map (homOfLE inside).op x)

/-- Lift the degree inclusion for a finite locally free input through sheafification to compare the
two sheaves in Proposition 7.9(3). -/
private def degreeGluedMap (M : X.Modules) (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    symmetricDegreeSheaf M n ⟶ degreeGlued M hM n :=
  (symmetricDegreeSheafHomEquiv M n _).symm (degreeToGlued M hM n)

/-- Local injectivity and surjectivity on additive presheaves suffice to invert the lifted module
map in Proposition 7.9(3). -/
private theorem moduleSheafificationLift_isIso (P : X.PresheafOfModules) (N : X.Modules)
    (g : P ⟶ N.val)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map g)]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf _).map g)] :
    IsIso ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)).symm g) := by
  suffices h : IsIso ((SheafOfModules.toSheaf.{u} X.ringCatSheaf).map
      ((PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.val)).symm g)) by
    letI := h
    exact (inferInstance : (SheafOfModules.toSheaf.{u} X.ringCatSheaf).ReflectsIsomorphisms).reflects _
  rw [PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm, Adjunction.homEquiv_counit]
  have h := (Opens.grothendieckTopology X).W_of_isLocallyBijective
    ((PresheafOfModules.toPresheaf _).map g)
  haveI : IsIso ((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
      ((PresheafOfModules.toPresheaf _).map g)) := ((Opens.grothendieckTopology X).W_iff _).mp h
  change IsIso (((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).map
    ((PresheafOfModules.toPresheaf _).map g)) ≫ _)
  infer_instance

/-- The two local tests identify the sheafified degree with its glued image for finite locally free
inputs in Proposition 7.9(3). -/
private instance degreeGluedMap_isIso (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ) : IsIso (degreeGluedMap M hM n) := by
  letI : Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.val).map (degreeToGlued M hM n)) :=
    degreeToGlued_locallyInjective M hM n
  letI : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.val).map (degreeToGlued M hM n)) :=
    degreeToGlued_locallySurjective M hM n
  exact moduleSheafificationLift_isIso (symmetricDegreePresheaf M n) (degreeGlued M hM n)
    (degreeToGlued M hM n)

/-- The sheafification adjunction recovers the presheaf comparison on unit sections, allowing affine
bijectivity to transfer in Proposition 7.9(3). -/
private theorem degreeGluedMap_unit (M : X.Modules) (hM : IsFiniteLocallyFreeModule M)
    (n : ℕ) (U : X.Opensᵒᵖ) (x : (symmetricDegreePresheaf M n).obj U) :
    (degreeGluedMap M hM n).val.app U ((symmetricDegreeSheafUnit M n).app U x) =
      (degreeToGlued M hM n).app U x := by
  have h := (symmetricDegreeSheafHomEquiv M n (degreeGlued M hM n)).apply_symm_apply
    (degreeToGlued M hM n)
  exact congrArg (fun f => f.app U x) h

/-- The original sheafification unit is bijective on each affine open.
This is derived from localization and affine-submodule gluing. -/
theorem symmetricDegreeSheafUnit_affine_bijective (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (n : ℕ) :
    Function.Bijective ((symmetricDegreeSheafUnit M n).app (op U.1)) := by
  letI : IsIso (degreeGluedMap M hM n) := degreeGluedMap_isIso M hM n
  haveI : IsIso ((degreeGluedMap M hM n).val.app (op U.1)) :=
    (SheafOfModules.evaluation X.ringCatSheaf (op U.1)).map_isIso (degreeGluedMap M hM n)
  have hα := (ConcreteCategory.isIso_iff_bijective
    ((degreeGluedMap M hM n).val.app (op U.1))).mp inferInstance
  constructor
  · intro x y h
    apply (degreeToGlued_affine_bijective M hM n U).injective
    rw [← degreeGluedMap_unit, ← degreeGluedMap_unit, h]
  · intro y
    obtain ⟨x, hx⟩ := (degreeToGlued_affine_bijective M hM n U).surjective
      ((degreeGluedMap M hM n).val.app (op U.1) y)
    exact ⟨x, hα.injective ((degreeGluedMap_unit M hM n (op U.1) x).trans hx)⟩

/-- Actual intrinsic degree coefficients equal affine sections of the actual
symmetric degree sheaf. The forward map is exactly its original sheafification unit. -/
def symmetricDegreeSheaf_affineSectionEquiv (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (n : ℕ) :
    intrinsicDegreePiece Γ(X, U.1) (M.val.obj (op U.1)) n ≃ₗ[Γ(X, U.1)]
      (symmetricDegreeSheaf M n).val.obj (op U.1) :=
  LinearEquiv.ofBijective ((symmetricDegreeSheafUnit M n).app (op U.1)).hom
    (symmetricDegreeSheafUnit_affine_bijective M hM U n)

/-- The affine comparison sends each intrinsic coefficient by the original unit. -/
@[simp] theorem symmetricDegreeSheaf_affineSectionEquiv_apply (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (n : ℕ)
    (x : intrinsicDegreePiece Γ(X, U.1) (M.val.obj (op U.1)) n) :
    symmetricDegreeSheaf_affineSectionEquiv M hM U n x =
      (symmetricDegreeSheafUnit M n).app (op U.1) x := rfl

/-- Quasi-coherence of the actual symmetric degree sheaf follows from its
identification with the existing affine-submodule gluing construction. -/
theorem symmetricDegreeSheaf_quasiCoherent (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    IsQuasiCoherentModule (symmetricDegreeSheaf M n) := by
  intro U
  obtain ⟨N, ⟨e⟩⟩ := (degreeAffineData M hM n).quasiCoherent
    (SymmetricAlgebraSheaf.isQuasiCoherent_algebra M hM.quasiCoherent) U
  exact ⟨N, ⟨e ≪≫ (Scheme.Modules.restrictFunctor U.property.fromSpec).mapIso
    (asIso (degreeGluedMap M hM n)).symm⟩⟩

end SHIGURE.PolynomialRealizations
