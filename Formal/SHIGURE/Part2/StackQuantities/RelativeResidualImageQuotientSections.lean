import Mathlib.Algebra.Category.CommAlgCat.Basic
import Formal.SHIGURE.Part2.Schemes.CommRingCoequalizerSurjectivity
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualProjectionIdeals

/-! # Actual image-ideal quotient sections on arbitrary tests

A ring coequalizer projection is surjective. Quasi-coherent affine
sections preserve the relevant algebra coequalizer, so the actual Law
projection identifies its section algebra with the quotient by its kernel
on every affine open, without choosing a global splitting chart.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualImageQuotientSections
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualOnStack ResidualProjectionIdeals
universe u

/-- The full-source algebra quotient projection is surjective on every affine open. -/
theorem quotientProjection_affine_surjective {X : Scheme.{u}}
    (E : X.Modules) (qcE : IsQuasiCoherentModule E) (C : Under X.sheaf)
    (qcC : IsQuasiCoherentSheafAlgebra C) (i : E ⟶ algebraUnderlyingModule C)
    (U : X.affineOpens) :
    Function.Surjective ((ResidualAlgebra.quotientπ E C i).right.val.app (op U.1)) := by
  let f := SymmetricAlgebraSheaf.lift E C i
  let g := SymmetricAlgebraSheaf.lift E C 0
  let z := coequalizerAffineSectionsIso f g (SymmetricAlgebraSheaf.isQuasiCoherent_algebra E qcE) qcC U
  have hπ : Function.Surjective (coequalizer.π (f.right.val.app (op U.1)) (g.right.val.app (op U.1))) :=
    commRing_cofork_projection_surjective _ (coequalizer.condition _ _) (coequalizerIsCoequalizer _ _)
  have h := z.commRingCatIsoToRingEquiv.surjective.comp hπ
  change Function.Surjective (coequalizer.π (f.right.val.app (op U.1)) (g.right.val.app (op U.1)) ≫ z.hom) at h
  rw [coequalizerAffineSectionsIso_π_hom] at h
  unfold ResidualAlgebra.quotientπ ResidualAlgebra.quotient
  exact h

/-- Surjectivity API for `originalLawProjection_affine_surjective`, transporting
the quasi-coherent affine quotient projection through the supplied recovery isomorphism. -/
private theorem recoveredProjection_affine_surjective {X : Scheme.{u}}
    (E : X.Modules) (qcE : IsQuasiCoherentModule E) (C : Under X.sheaf)
    (qcC : IsQuasiCoherentSheafAlgebra C) (i : E ⟶ algebraUnderlyingModule C)
    (D : Under X.sheaf) (recovery : D ≅ ResidualAlgebra.quotient E C i)
    (U : X.affineOpens) :
    Function.Surjective ((ResidualAlgebra.quotientπ E C i ≫ recovery.inv).right.val.app (op U.1)) := by
  let z := ((Under.forget X.sheaf ⋙ sheafToPresheaf _ CommRingCat ⋙
    (evaluation X.Opensᵒᵖ CommRingCat).obj (op U.1)).mapIso recovery).symm
  exact z.commRingCatIsoToRingEquiv.surjective.comp (quotientProjection_affine_surjective E qcE C qcC i U)

/-- Section-algebra map used by `projectionKernelAlgEquiv`; the algebra-sheaf
morphism supplies compatibility with the structure-ring action. -/
private def sectionAlgHom {X : Scheme.{u}} {C D : Under X.sheaf} (p : C ⟶ D) (U : X.Opens) :
    letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
    C.right.val.obj (op U) →ₐ[Γ(X, U)] D.right.val.obj (op U) := by
  letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
  exact { toRingHom := (p.right.val.app (op U)).hom
          commutes' := fun r => congrArg (fun f : X.sheaf ⟶ D.right => f.val.app (op U) r) (Under.w p) }

/-- Kernel-quotient coordinates for `originalLawImageQuotientAlgEquiv`,
using the supplied surjectivity and the section-algebra first isomorphism theorem. -/
private def projectionKernelAlgEquiv {X : Scheme.{u}} {C D : Under X.sheaf}
    (p : C ⟶ D) (U : X.Opens) (surjective : Function.Surjective (p.right.val.app (op U))) :
    letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
    D.right.val.obj (op U) ≃ₐ[Γ(X, U)]
      (C.right.val.obj (op U) ⧸ RingHom.ker (p.right.val.app (op U)).hom) := by
  letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
  exact (Ideal.quotientKerAlgEquivOfSurjective (f := sectionAlgHom p U) surjective).symm

/-- Projection API for `projectionKernelAlgEquiv`, reading an image section
as the original section class in the kernel quotient. -/
private theorem projectionKernelAlgEquiv_projection {X : Scheme.{u}} {C D : Under X.sheaf}
    (p : C ⟶ D) (U : X.Opens) (surjective : Function.Surjective (p.right.val.app (op U)))
    (a : C.right.val.obj (op U)) :
    letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
    projectionKernelAlgEquiv p U surjective (p.right.val.app (op U) a) =
      Ideal.Quotient.mk (RingHom.ker (p.right.val.app (op U)).hom) a := by
  letI : Algebra Γ(X, U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  letI : Algebra Γ(X, U) (D.right.val.obj (op U)) := (D.hom.val.app (op U)).hom.toAlgebra
  exact Ideal.quotientKerAlgEquivOfSurjective_symm_apply (f := sectionAlgHom p U) surjective a

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The actual Law projection is surjective on affine sections on every original test. -/
theorem originalLawProjection_affine_surjective (T : CoGrothendieck F) (U : T.base.affineOpens) :
    Function.Surjective ((originalLawProjection P valid atlas hA T).right.val.app (op U.1)) :=
  recoveredProjection_affine_surjective ((originalResidualModule P valid atlas hA).module T)
    ((originalResidualModule_properties P valid atlas hA).1 T)
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf_quasiCoherent
    (originalResidualInclusion P valid atlas hA T)
    ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
    ((originalResidualSourceData P valid atlas hA).sheafIso T) U

/-- On every affine open of every test, the actual Law algebra is the quotient by its actual image ideal. -/
def originalLawImageQuotientAlgEquiv (T : CoGrothendieck F) (U : T.base.affineOpens) :
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    let D := ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T.base, U.1) (D.right.val.obj (op U.1)) := (D.hom.val.app (op U.1)).hom.toAlgebra
    D.right.val.obj (op U.1) ≃ₐ[Γ(T.base, U.1)]
      (C.right.val.obj (op U.1) ⧸ originalLawImageIdeal P valid atlas hA T U.1) :=
  projectionKernelAlgEquiv (originalLawProjection P valid atlas hA T) U.1
    (originalLawProjection_affine_surjective P valid atlas hA T U)

/-- The all-test quotient comparison as an isomorphism of actual section algebras. -/
def originalLawImageQuotientIso (T : CoGrothendieck F) (U : T.base.affineOpens) :
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    let D := ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T.base, U.1) (D.right.val.obj (op U.1)) := (D.hom.val.app (op U.1)).hom.toAlgebra
    CommAlgCat.of Γ(T.base, U.1) (D.right.val.obj (op U.1)) ≅
      CommAlgCat.of Γ(T.base, U.1)
        (C.right.val.obj (op U.1) ⧸ originalLawImageIdeal P valid atlas hA T U.1) := by
  let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
  let D := ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
  letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T.base, U.1) (D.right.val.obj (op U.1)) := (D.hom.val.app (op U.1)).hom.toAlgebra
  exact CommAlgCat.isoMk (originalLawImageQuotientAlgEquiv P valid atlas hA T U)

/-- The all-test image quotient comparison reads the actual original projection. -/
theorem originalLawImageQuotientAlgEquiv_projection (T : CoGrothendieck F) (U : T.base.affineOpens)
    (a : ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf.right.val.obj (op U.1)) :
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    let D := ((originalLawAlgebra P valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(T.base, U.1) (D.right.val.obj (op U.1)) := (D.hom.val.app (op U.1)).hom.toAlgebra
    originalLawImageQuotientAlgEquiv P valid atlas hA T U
      ((originalLawProjection P valid atlas hA T).right.val.app (op U.1) a) =
        Ideal.Quotient.mk (originalLawImageIdeal P valid atlas hA T U.1) a :=
  projectionKernelAlgEquiv_projection (originalLawProjection P valid atlas hA T) U.1
    (originalLawProjection_affine_surjective P valid atlas hA T U) a

end SHIGURE.StackQuantities.ResidualImageQuotientSections
