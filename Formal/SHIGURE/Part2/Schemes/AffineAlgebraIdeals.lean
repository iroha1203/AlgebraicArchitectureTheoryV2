import Formal.SHIGURE.Part2.Schemes.AlgebraModuleAffinePullback
import Formal.SHIGURE.Part2.Schemes.AffineSchemeAlgebraIso
import Formal.SHIGURE.Part2.Descent.ExtensionAlgebraTensor
import Mathlib.RingTheory.Flat.Basic

/-! # Ideal sources in actual affine algebra sheaves

The associated module of an ideal retains the ideal as its coefficient
module. Scalar extension therefore retains the full tensor source.
-/

noncomputable section

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Scheme.Modules
open scoped TensorProduct ChangeOfRings

universe u

namespace AffineAlgebraIdeals

variable (R : CommRingCat.{u}) (A : Type u) [CommRing A] [Algebra R A]

/-- The actual algebra on `Spec R` given by the affine `R`-algebra `A`. -/
def algebraSheaf : Under (Spec R).sheaf :=
  directImageStructure (Spec.map (CommRingCat.ofHom (algebraMap R A)))

/-- The affine direct-image algebra is quasi-coherent. -/
theorem algebraSheaf_quasiCoherent : IsQuasiCoherentSheafAlgebra (algebraSheaf R A) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap R A))
  exact IsQuasiCoherentModule.ofIso
    ((algebraUnderlyingFunctor (Spec R)).mapIso
      (QuasiCoherentAlgebra.ofAffineAlgebraSheafIso f))
    (QuasiCoherentAlgebra.ofAffine f).algebraSheaf_quasiCoherent

/-- The global sections of the actual affine algebra, with their original
`R`-action, are the original algebra `A` as a module. -/
def algebraSectionsIso :
    (moduleSpecΓFunctor (R := R)).obj (algebraUnderlyingModule (algebraSheaf R A)) ≅
      ModuleCat.of R A := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv
  refine LinearEquiv.toModuleIso
    (X₁ := (moduleSpecΓFunctor (R := R)).obj
      (algebraUnderlyingModule (algebraSheaf R A))) (X₂ := ModuleCat.of R A)
    { e.toAddEquiv with map_smul' := fun r x => ?_ }
  let x' : Γ(Spec (CommRingCat.of A), ⊤) := x
  change e ((Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
    ((Scheme.ΓSpecIso R).inv r) * x') = r • e x'
  rw [map_mul, Algebra.smul_def]
  congr 1
  have h := congrArg (fun k : R ⟶ Γ(Spec (CommRingCat.of A), ⊤) => k r)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R A)))
  change (Scheme.ΓSpecIso (CommRingCat.of A)).inv (algebraMap R A r) =
    (Spec.map (CommRingCat.ofHom (algebraMap R A))).appTop
      ((Scheme.ΓSpecIso R).inv r) at h
  rw [← h]
  exact (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id_apply _

/-- The standard associated module is canonically the underlying module
of the actual affine algebra sheaf. -/
def algebraUnderlyingIso :
    tilde (ModuleCat.of R A) ≅ algebraUnderlyingModule (algebraSheaf R A) := by
  let M := algebraUnderlyingModule (algebraSheaf R A)
  haveI : IsIso M.fromTildeΓ := isIso_fromTildeΓ_iff.mpr
    ((affineQuasiCoherent_iff_essImage R M).mp (algebraSheaf_quasiCoherent R A))
  exact (tilde.functor R).mapIso (algebraSectionsIso R A).symm ≪≫ asIso M.fromTildeΓ

/-- Injective coefficient maps give monomorphisms of actual associated modules. -/
private theorem tilde_map_mono {R : CommRingCat.{u}} {M N : ModuleCat R}
    (f : M ⟶ N) (hf : Function.Injective f.hom) : Mono (C := (Spec R).Modules) (tilde.map f) := by
  constructor
  intro P g h w
  apply Scheme.Modules.hom_ext
  intro U
  ext a
  apply Subtype.ext
  funext p
  apply LocalizedModule.map_injective p.1.asIdeal.primeCompl f.hom hf
  have hw := congrArg (fun k : P ⟶ tilde N => ((k.val.app (op U)) a).1 p) w
  exact hw

/-- The ideal source is the actual associated module of all elements of `I`. -/
def idealModule (I : Ideal A) : (Spec R).Modules := tilde (ModuleCat.of R I)

/-- The ideal source is quasi-coherent without a finiteness assumption. -/
theorem idealModule_quasiCoherent (I : Ideal A) : IsQuasiCoherentModule (idealModule R A I) :=
  isQuasiCoherentModule_of_tilde _ ⟨ModuleCat.of R I, ⟨Iso.refl _⟩⟩

/-- Inclusion of the original ideal into the actual affine algebra module. -/
def idealInclusion (I : Ideal A) :
    idealModule R A I ⟶ algebraUnderlyingModule (algebraSheaf R A) :=
  tilde.map (ModuleCat.ofHom (I.subtype.restrictScalars R)) ≫ (algebraUnderlyingIso R A).hom

/-- The original ideal sheaf includes monomorphically into its algebra. -/
instance idealInclusion_mono (I : Ideal A) : Mono (idealInclusion R A I) := by
  letI := tilde_map_mono (ModuleCat.ofHom (I.subtype.restrictScalars R)) Subtype.val_injective
  unfold idealInclusion
  infer_instance

variable (S : CommRingCat.{u}) [Algebra R S]

/-- Scalar extension written with the original tensor coefficient module. -/
def tensorCoefficientFunctor : ModuleCat R ⥤ ModuleCat S where
  obj M := ModuleCat.of S (S ⊗[R] M)
  map f := ModuleCat.ofHom (f.hom.baseChange S)
  map_id M := by
    apply ModuleCat.hom_ext
    exact LinearMap.baseChange_id (R := R) (A := S) (M := M)
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact LinearMap.baseChange_comp (A := S) f.hom g.hom

/-- Extension of scalars and the tensor coefficient functor agree naturally. -/
def tensorCoefficientIso :
    ModuleCat.extendScalars (algebraMap R S) ≅ tensorCoefficientFunctor R S :=
  NatIso.ofComponents (fun M => CoefficientDescent.extendScalarsTensorIso (B := S) M)
    (fun f => CoefficientDescent.extendScalarsTensorIso_natural (B := S) f)

/-- The affine tensor comparison is constructed as a natural isomorphism
before specializing to any coefficient module. -/
def tensorPullbackNatIso :
    tilde.functor R ⋙ Scheme.Modules.pullback
        (Spec.map (CommRingCat.ofHom (algebraMap R S))) ≅
      tensorCoefficientFunctor R S ⋙ tilde.functor S :=
  tildePullbackIso (CommRingCat.ofHom (algebraMap R S)) ≪≫
    Functor.isoWhiskerRight (tensorCoefficientIso R S) (tilde.functor S)

/-- Arbitrary affine pullback retains the full scalar-extension module. -/
def tensorPullbackIso (M : ModuleCat R) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (tilde M) ≅
      tilde (ModuleCat.of S (S ⊗[R] M)) :=
  (tensorPullbackNatIso R S).app M

/-- The affine tensor comparison preserves every original coefficient map. -/
theorem tensorPullbackIso_naturality {M N : ModuleCat R} (f : M ⟶ N) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map (tilde.map f) ≫
        (tensorPullbackIso R S N).hom =
      (tensorPullbackIso R S M).hom ≫ tilde.map (ModuleCat.ofHom (f.hom.baseChange S)) :=
  (tensorPullbackNatIso R S).hom.naturality f

/-- The pulled-back ideal source is `S ⊗_R I`, even when the base change is nonflat. -/
def idealPullbackIso (I : Ideal A) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (idealModule R A I) ≅
      tilde (ModuleCat.of S (S ⊗[R] I)) :=
  tensorPullbackIso R S (ModuleCat.of R I)

/-- The tensor algebra module is identified with the underlying module
of the actual algebra pullback, using the canonical algebra/module comparison. -/
def tensorAlgebraUnderlyingIso :
    tilde (ModuleCat.of S (S ⊗[R] A)) ≅
      algebraUnderlyingModule
        ((pullbackAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
          (algebraSheaf R A)) :=
  (tensorPullbackIso R S (ModuleCat.of R A)).symm ≪≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).mapIso
      (algebraUnderlyingIso R A) ≪≫
    pullbackAlgebraUnderlyingModuleIso _ _ (algebraSheaf_quasiCoherent R A)

/-- The pulled-back source map lands in the actual pulled-back algebra module. -/
def idealPullbackInclusion (I : Ideal A) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (idealModule R A I) ⟶
      algebraUnderlyingModule
        ((pullbackAlgebra (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj
          (algebraSheaf R A)) :=
  (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map (idealInclusion R A I) ≫
    (pullbackAlgebraUnderlyingModuleIso _ _ (algebraSheaf_quasiCoherent R A)).hom

/-- Under the canonical source and ambient comparisons, the actual pullback
inclusion is the original tensor of the coefficient inclusion. -/
theorem idealPullbackInclusion_eq (I : Ideal A) :
    idealPullbackInclusion R A S I =
      (idealPullbackIso R A S I).hom ≫
        tilde.map (ModuleCat.ofHom ((I.subtype.restrictScalars R).baseChange S)) ≫
          (tensorAlgebraUnderlyingIso R A S).hom := by
  have h := tensorPullbackIso_naturality R S
    (ModuleCat.ofHom (I.subtype.restrictScalars R))
  have h' := congrArg (fun k => k ≫ (tensorPullbackIso R S (ModuleCat.of R A)).inv ≫
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).map
      (algebraUnderlyingIso R A).hom ≫
    (pullbackAlgebraUnderlyingModuleIso _ _ (algebraSheaf_quasiCoherent R A)).hom) h
  unfold idealPullbackInclusion idealInclusion tensorAlgebraUnderlyingIso idealPullbackIso
  simpa only [Functor.map_comp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc] using h'

/-- Flatness is used only to retain monicity after the arbitrary pullback. -/
instance idealPullbackInclusion_mono [Module.Flat R S] (I : Ideal A) :
    Mono (idealPullbackInclusion R A S I) := by
  have hinj : Function.Injective ((I.subtype.restrictScalars R).baseChange S) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  letI := tilde_map_mono (ModuleCat.ofHom ((I.subtype.restrictScalars R).baseChange S)) hinj
  rw [idealPullbackInclusion_eq]
  infer_instance

end AffineAlgebraIdeals

end SHIGURE.SchemeDescent
