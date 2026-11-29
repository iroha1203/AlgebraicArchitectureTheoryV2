import Formal.SHIGURE.Part2.StackQuantities.SymmetricAlgebraSheaf
import Formal.SHIGURE.Part2.Schemes.AffineRestrictionSections

/-! # Actual affine symmetric-algebra section comparisons

The comparisons use original module restrictions and actual algebra sheaf
sections. They are constructed before choosing any residual ideal.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualNativeComparisons
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open scoped TensorProduct Classical
universe u

/-- The original affine symmetric algebra restricts by scalar extension
of the actual module sections. -/
def symmetricAffineRestrictionIso {X : Scheme.{u}} (E : X.Modules)
    (qc : IsQuasiCoherentModule E) (U V : X.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (Γ(X, V.1) ⊗[Γ(X, U.1)] SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) ≃ₐ[Γ(X, V.1)]
      SymmetricAlgebra Γ(X, V.1) (E.val.obj (op V.1)) := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  exact (SHIGURE.baseChangeSymmetric Γ(X, V.1) (E.val.obj (op U.1))).trans
    (SHIGURE.symmetricMapEquiv (affineRestrictionSectionsEquiv E qc U V inside))

/-- The scalar-extension comparison on affine symmetric algebras sends the
tensor unit inclusion to the symmetric-algebra presheaf restriction. -/
theorem symmetricAffineRestrictionIso_unit {X : Scheme.{u}} (E : X.Modules)
    (qc : IsQuasiCoherentModule E) (U V : X.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (symmetricAffineRestrictionIso E qc U V inside).toRingHom.comp
        (Algebra.TensorProduct.includeRight : SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1)) →ₐ[Γ(X, U.1)]
          Γ(X, V.1) ⊗[Γ(X, U.1)] SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))).toRingHom =
      ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom := by
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  apply SymmetricAlgebraSheaf.ringHom_ext
  · intro a
    change SHIGURE.symmetricMapEquiv (affineRestrictionSectionsEquiv E qc U V inside)
      (SHIGURE.symmetricLocalizationMap Γ(X, V.1) (E.val.obj (op U.1))
        (algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) a)) = (SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op
          (algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) a)
    rw [SHIGURE.symmetricLocalizationMap_algebraMap, AlgEquiv.commutes,
      SymmetricAlgebraSheaf.presheaf_map_algebraMap]
    rfl
  · intro m
    change SHIGURE.symmetricMapEquiv (affineRestrictionSectionsEquiv E qc U V inside)
      (SHIGURE.symmetricLocalizationMap Γ(X, V.1) (E.val.obj (op U.1))
        (SymmetricAlgebra.ι Γ(X, U.1) (E.val.obj (op U.1)) m)) = (SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op
          (SymmetricAlgebra.ι Γ(X, U.1) (E.val.obj (op U.1)) m)
    rw [SHIGURE.symmetricLocalizationMap_ι, SHIGURE.symmetricMapEquiv_ι,
      affineRestrictionSectionsEquiv_unit, SymmetricAlgebraSheaf.presheaf_map_ι]
    rfl

/-- The actual affine algebra-section comparisons commute with the actual
sheaf restriction, before selecting any residual ideals. -/
theorem affineSectionIso_restrict {X : Scheme.{u}} (E : X.Modules)
    (qc : IsQuasiCoherentModule E) (U V : X.affineOpens) (inside : V.1 ≤ U.1)
    (x : SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) :
    (SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op
        (SymmetricAlgebraSheaf.affineSectionIso E qc U x) =
      SymmetricAlgebraSheaf.affineSectionIso E qc V
        ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op x) := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(X, V.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op V.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op V.1)).hom.toAlgebra
  have h : ((SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op).hom.comp
      (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom =
      (SymmetricAlgebraSheaf.affineSectionIso E qc V).toRingHom.comp
        ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom := by
    apply SymmetricAlgebraSheaf.ringHom_ext
    · intro a
      change (SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op
          (SymmetricAlgebraSheaf.affineSectionIso E qc U (algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) a)) =
        SymmetricAlgebraSheaf.affineSectionIso E qc V
          ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op (algebraMap Γ(X, U.1) (SymmetricAlgebra Γ(X, U.1) (E.val.obj (op U.1))) a))
      rw [SymmetricAlgebraSheaf.presheaf_map_algebraMap, AlgEquiv.commutes, AlgEquiv.commutes]
      exact (congrArg (fun g => g a)
        ((SymmetricAlgebraSheaf.algebra E).hom.val.naturality (homOfLE inside).op)).symm
    · intro m
      change (SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op
          (SymmetricAlgebraSheaf.affineSectionIso E qc U (SymmetricAlgebra.ι Γ(X, U.1) (E.val.obj (op U.1)) m)) =
        SymmetricAlgebraSheaf.affineSectionIso E qc V
          ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op (SymmetricAlgebra.ι Γ(X, U.1) (E.val.obj (op U.1)) m))
      rw [SymmetricAlgebraSheaf.presheaf_map_ι, SymmetricAlgebraSheaf.affineSectionIso_ι]
      change (SymmetricAlgebraSheaf.algebra E).right.val.map (homOfLE inside).op
          ((SymmetricAlgebraSheaf.ι E).val.app (op U.1) m) =
        SymmetricAlgebraSheaf.affineSectionIso E qc V
          (SymmetricAlgebra.ι Γ(X, V.1) (E.val.obj (op V.1))
            (E.val.map (homOfLE inside).op m))
      rw [SymmetricAlgebraSheaf.affineSectionIso_ι]
      exact (PresheafOfModules.naturality_apply (SymmetricAlgebraSheaf.ι E).val
        (homOfLE inside).op m).symm
  exact congrArg (fun f => f x) h

/-- The native algebra sections restrict by the same actual tensor map. -/
def nativeAffineRestrictionIso {X : Scheme.{u}} (E : X.Modules)
    (qc : IsQuasiCoherentModule E) (U V : X.affineOpens) (inside : V.1 ≤ U.1) :
    let C := SymmetricAlgebraSheaf.algebra E
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    letI : Algebra Γ(X, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(X, V.1) (C.right.val.obj (op V.1)) := (C.hom.val.app (op V.1)).hom.toAlgebra
    (Γ(X, V.1) ⊗[Γ(X, U.1)] C.right.val.obj (op U.1)) ≃ₐ[Γ(X, V.1)]
      C.right.val.obj (op V.1) := by
  let C := SymmetricAlgebraSheaf.algebra E
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  letI : Algebra Γ(X, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(X, V.1) (C.right.val.obj (op V.1)) := (C.hom.val.app (op V.1)).hom.toAlgebra
  exact ((Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X, V.1) ≃ₐ[Γ(X, V.1)] Γ(X, V.1))
      (SymmetricAlgebraSheaf.affineSectionIso E qc U).symm).trans
        (symmetricAffineRestrictionIso E qc U V inside)).trans
          (SymmetricAlgebraSheaf.affineSectionIso E qc V)

/-- The tensor unit inclusion followed by the native algebra-section
comparison is the actual restriction map from the larger affine open to the smaller. -/
theorem nativeAffineRestrictionIso_unit {X : Scheme.{u}} (E : X.Modules)
    (qc : IsQuasiCoherentModule E) (U V : X.affineOpens) (inside : V.1 ≤ U.1) :
    let C := SymmetricAlgebraSheaf.algebra E
    letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
      (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
    letI : Algebra Γ(X, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    letI : Algebra Γ(X, V.1) (C.right.val.obj (op V.1)) := (C.hom.val.app (op V.1)).hom.toAlgebra
    (nativeAffineRestrictionIso E qc U V inside).toRingHom.comp
      (Algebra.TensorProduct.includeRight : C.right.val.obj (op U.1) →ₐ[Γ(X, U.1)]
        Γ(X, V.1) ⊗[Γ(X, U.1)] C.right.val.obj (op U.1)).toRingHom =
      (C.right.val.map (homOfLE inside).op).hom := by
  let C := SymmetricAlgebraSheaf.algebra E
  letI : Algebra Γ(X, U.1) Γ(X, V.1) :=
    (X.presheaf.map (homOfLE inside).op).hom.toAlgebra
  letI : Algebra Γ(X, U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(X, V.1) (C.right.val.obj (op V.1)) := (C.hom.val.app (op V.1)).hom.toAlgebra
  apply RingHom.ext
  intro x
  change SymmetricAlgebraSheaf.affineSectionIso E qc V
    (symmetricAffineRestrictionIso E qc U V inside
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : Γ(X, V.1) ≃ₐ[Γ(X, V.1)] Γ(X, V.1))
        (SymmetricAlgebraSheaf.affineSectionIso E qc U).symm) (1 ⊗ₜ[Γ(X, U.1)] x))) = _
  rw [Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change SymmetricAlgebraSheaf.affineSectionIso E qc V
    (symmetricAffineRestrictionIso E qc U V inside
      (1 ⊗ₜ[Γ(X, U.1)] (SymmetricAlgebraSheaf.affineSectionIso E qc U).symm x)) = _
  have hu := congrArg (fun f => f ((SymmetricAlgebraSheaf.affineSectionIso E qc U).symm x))
    (symmetricAffineRestrictionIso_unit E qc U V inside)
  have hn := affineSectionIso_restrict E qc U V inside
    ((SymmetricAlgebraSheaf.affineSectionIso E qc U).symm x)
  rw [AlgEquiv.apply_symm_apply] at hn
  exact (congrArg (SymmetricAlgebraSheaf.affineSectionIso E qc V) hu).trans hn.symm

end SHIGURE.StackQuantities.ResidualNativeComparisons
