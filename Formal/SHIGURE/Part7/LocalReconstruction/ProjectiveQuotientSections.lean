import Formal.SHIGURE.Part2.Schemes.AffineAlgebraIdealQuotients
import Mathlib.RingTheory.Localization.BaseChange

/-! # Actual sections of the affine algebra sheaf on each principal open

## Implementation notes

We use the direct image algebra sheaf of Part 2. Its sections over a principal
open of the coefficient spectrum are the sections of the structure sheaf on
the inverse image open. That inverse image is again principal. Localization
therefore identifies these sections with the tensor over the coefficient
ring. Global and principal restrictions compute the actual algebra maps.
-/

universe u

namespace SHIGURE.Reconstruction.ProjectiveEquation.Affine

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent SchemeDescent.AffineAlgebraIdeals
open scoped TensorProduct

noncomputable section

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- The coefficient scheme on which all the local substitutions will live. -/
abbrev base := Spec (CommRingCat.of R)

/-- The actual quasi-coherent sheaf of algebras on the coefficient scheme. -/
abbrev sheaf := algebraSheaf (CommRingCat.of R) A

/-- A principal open of the base. -/
abbrev principal (f : R) : (base R).Opens := PrimeSpectrum.basicOpen f

/-- Recover the original algebra by the global-section identification of Part 2. -/
def global : A ≃+* (sheaf R A).right.val.obj (op ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv

/-- The inverse image of the principal open in the direct-image definition. -/
abbrev Sections (f : R) :=
  (Spec.structureSheaf A).val.obj (op (PrimeSpectrum.basicOpen (algebraMap R A f)))

/-- Restricting a global function is localization at the given coefficient. -/
theorem restrict_global (f : R) (x : A) :
    (sheaf R A).right.val.map (homOfLE (show principal R f ≤ ⊤ from le_top)).op (global R A x) =
      algebraMap A (Sections R A f) x := rfl

/-- The comparison on a principal open, with coefficients on the left as in Appendix B.3. -/
def tensorSections (f : R) : Localization.Away f ⊗[R] A ≃+* Sections R A f := by
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := Localization.Away f) (B := A)
  exact (IsLocalization.Away.tensorRightEquiv A (r := f) (A := Localization.Away f)).toRingEquiv.trans
    (IsLocalization.algEquiv (Submonoid.powers (algebraMap R A f))
      (Localization.Away (algebraMap R A f)) (Sections R A f)).toRingEquiv

/-- The comparison maps the actual tensor unit insertion to restriction. -/
theorem tensorSections_one (f : R) (x : A) :
    tensorSections R A f (1 ⊗ₜ[R] x) = algebraMap A (Sections R A f) x := by
  letI := Algebra.TensorProduct.rightAlgebra (R := R) (A := Localization.Away f) (B := A)
  let e := (IsLocalization.Away.tensorRightEquiv A (r := f) (A := Localization.Away f)).trans
    (IsLocalization.algEquiv (Submonoid.powers (algebraMap R A f))
      (Localization.Away (algebraMap R A f)) (Sections R A f))
  exact e.commutes x

/-- The universal property at a principal open applies to the actual sections. -/
theorem section_ext (f : R) {B : Type u} [CommRing B]
    {p q : Sections R A f →+* B}
    (h : ∀ x, p (algebraMap A (Sections R A f) x) = q (algebraMap A (Sections R A f) x)) :
    p = q :=
  IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R A f)) (RingHom.ext h)

variable {A} {B : Type u} [CommRing B] [Algebra R B]

/-- The actual sheaf map applied to a whole principal open. -/
def localMap (φ : sheaf R A ⟶ sheaf R B) (f : R) : Sections R A f →+* Sections R B f :=
  (φ.right.val.app (op (principal R f))).hom

/-- Global sections of the induced algebra sheaf map are the original homomorphism. -/
theorem global_map (φ : A →ₐ[R] B) (x : A) :
    (algebraSheafMap (.of R) A φ).right.val.app (op ⊤) (global R A x) =
      global R B (φ x) := by
  apply (global R B).symm.injective
  rw [RingEquiv.symm_apply_apply]
  have h := algebraSectionsIso_naturality (CommRingCat.of R) A φ
  have e := congrArg (fun m => m.hom (global R A x)) h
  change (global R B).symm _ = φ ((global R A).symm (global R A x)) at e
  rw [RingEquiv.symm_apply_apply] at e
  exact e

/-- Restriction and the sheaf map commute on the images of all global classes. -/
theorem localMap_global (φ : sheaf R A ⟶ sheaf R B) (f : R) (x : A) :
    localMap R φ f (algebraMap A (Sections R A f) x) =
      (sheaf R B).right.val.map (homOfLE (show principal R f ≤ ⊤ from le_top)).op
        (φ.right.val.app (op ⊤) (global R A x)) := by
  exact congrArg (fun g => g (global R A x)) (φ.right.val.naturality
    (homOfLE (show principal R f ≤ ⊤ from le_top)).op)

/-- On the localized algebra the substitution is computed on all original elements. -/
theorem localMap_algebraMap (φ : A →ₐ[R] B) (f : R) (x : A) :
    localMap R (algebraSheafMap (.of R) A φ) f (algebraMap A (Sections R A f) x) =
      algebraMap B (Sections R B f) (φ x) := by
  rw [localMap_global, global_map, restrict_global]

end

end SHIGURE.Reconstruction.ProjectiveEquation.Affine
