import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricDegreeAffineSections

/-! # Local freeness and the actual inclusion of symmetric degree sheaves

The affine comparison retains the original symmetric-algebra inclusion.
Injectivity on the affine basis consequently proves that the actual degree
sheaf inclusion is monic. Finite local freeness is checked using the actual
affine coefficient modules, rather than an assumption on global sections.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TopologicalSpace
open SHIGURE.CoefficientDescent

section Coefficients

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- For finitely many variables, homogeneous projection splits the inclusion and maps bounded
polynomials onto the degree piece in Proposition 7.9(3). -/
private theorem homogeneous_finite_projective (κ : Type v) [Finite κ] (n : ℕ) :
    Module.Finite R (MvPolynomial.homogeneousSubmodule κ R n) ∧
      Module.Projective R (MvPolynomial.homogeneousSubmodule κ R n) := by
  let H := MvPolynomial.homogeneousSubmodule κ R n
  let B := MvPolynomial.restrictTotalDegree κ R n
  let p : MvPolynomial κ R →ₗ[R] H :=
    (MvPolynomial.homogeneousComponent n).codRestrict H
      (fun x => MvPolynomial.homogeneousComponent_mem n x)
  have hs : p.comp H.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change MvPolynomial.homogeneousComponent n x.val = x.val
    rw [MvPolynomial.homogeneousComponent_of_mem x.property, if_pos rfl]
  let q : B →ₗ[R] H := p.comp B.subtype
  have hq : Function.Surjective q := by
    intro x
    have hx : x.val ∈ B :=
      (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr x.property.totalDegree_le
    refine ⟨⟨x.val, hx⟩, ?_⟩
    apply Subtype.ext
    change MvPolynomial.homogeneousComponent n x.val = x.val
    rw [MvPolynomial.homogeneousComponent_of_mem x.property, if_pos rfl]
  exact ⟨Module.Finite.of_surjective q hq, Module.Projective.of_split H.subtype p hs⟩

/-- The standard basis transfers finite projectivity from homogeneous polynomials to the free
module's intrinsic degree in Proposition 7.9(3). -/
private theorem finiteFreeDegree_finite_projective (k n : ℕ) :
    Module.Finite R (intrinsicDegreePiece R (Fin k → R) n) ∧
      Module.Projective R (intrinsicDegreePiece R (Fin k → R) n) := by
  let b := Pi.basisFun R (Fin k)
  let e : intrinsicDegreePiece R (Fin k → R) n ≃ₗ[R]
      MvPolynomial.homogeneousSubmodule (Fin k) R n :=
    (freeSymPowerDegreeEquiv b n).symm.trans (homogeneousSymPowerEquiv b n)
  have hH := homogeneous_finite_projective (R := R) (Fin k) n
  letI := hH.1
  letI := hH.2
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

/-- The intrinsic symmetric degree of a finite projective module is finite
projective. A finite free retraction and the actual degree maps generate
both properties, without taking invariants or dividing by factorials. -/
theorem intrinsicDegreePiece_finite_projective [Module.Finite R M] [Module.Projective R M]
    (n : ℕ) : Module.Finite R (intrinsicDegreePiece R M n) ∧
      Module.Projective R (intrinsicDegreePiece R M n) := by
  obtain ⟨k, r, hr⟩ := Module.Finite.exists_fin' R M
  obtain ⟨i, hri⟩ := r.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top_of_surjective r hr)
  have hF := finiteFreeDegree_finite_projective (R := R) k n
  letI := hF.1
  letI := hF.2
  have hs := degreePieceMap_retraction i r hri n
  have honto : Function.Surjective (degreePieceMap r n) := by
    intro x
    exact ⟨degreePieceMap i n x, DFunLike.congr_fun hs x⟩
  exact ⟨Module.Finite.of_surjective (degreePieceMap r n) honto,
    Module.Projective.of_split (degreePieceMap i n) (degreePieceMap r n) hs⟩

/-- The existing finite-principal-cover definition of finite local freeness
is preserved by every intrinsic symmetric degree, including degree zero. -/
theorem intrinsicDegreePiece_finiteLocallyFree (h : FiniteLocallyFree R M) (n : ℕ) :
    FiniteLocallyFree R (intrinsicDegreePiece R M n) := by
  obtain ⟨hfinite, hprojective⟩ := finiteLocallyFree_iff_finite_projective.mp h
  letI := hfinite
  letI := hprojective
  exact finiteLocallyFree_iff_finite_projective.mpr (intrinsicDegreePiece_finite_projective n)

end Coefficients

variable {X : Scheme.{u}}

/-- In the existing affine symmetric-algebra chart, the actual sheaf
inclusion is exactly the canonical intrinsic-degree subtype inclusion. -/
theorem symmetricDegreeSheaf_affineInclusion (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (n : ℕ)
    (x : intrinsicDegreePiece Γ(X, U.1) (M.val.obj (op U.1)) n) :
    letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra M).right.val.obj (op U.1)) :=
      ((SymmetricAlgebraSheaf.algebra M).hom.val.app (op U.1)).hom.toAlgebra
    (symmetricDegreeInclusion M n).val.app (op U.1)
        (symmetricDegreeSheaf_affineSectionEquiv M hM U n x) =
      SymmetricAlgebraSheaf.affineSectionIso M hM.quasiCoherent U x.val := by
  have h := congrArg (fun f => f.app (op U.1) x) (symmetricDegreeInclusion_restrict M n)
  exact h

/-- The actual inclusion is injective on each affine section module. -/
theorem symmetricDegreeInclusion_affine_injective (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (U : X.affineOpens) (n : ℕ) :
    Function.Injective ((symmetricDegreeInclusion M n).val.app (op U.1)) := by
  letI : Algebra Γ(X, U.1) ((SymmetricAlgebraSheaf.algebra M).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra M).hom.val.app (op U.1)).hom.toAlgebra
  intro x y h
  obtain ⟨a, rfl⟩ := (symmetricDegreeSheaf_affineSectionEquiv M hM U n).surjective x
  obtain ⟨b, rfl⟩ := (symmetricDegreeSheaf_affineSectionEquiv M hM U n).surjective y
  apply congrArg (symmetricDegreeSheaf_affineSectionEquiv M hM U n)
  apply Subtype.ext
  apply (SymmetricAlgebraSheaf.affineSectionIso M hM.quasiCoherent U).injective
  rw [← symmetricDegreeSheaf_affineInclusion, ← symmetricDegreeSheaf_affineInclusion]
  exact h

/-- The original degree inclusion is a monomorphism of actual module sheaves.
Affine-basis separation supplies cancellation on all opens. -/
theorem symmetricDegreeInclusion_mono (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ) : Mono (symmetricDegreeInclusion M n) := by
  constructor
  intro P a b h
  apply (Scheme.Modules.toPresheaf X).map_injective
  have hb : Opens.IsBasis (Set.range (fun U : X.affineOpens => U.1)) := by
    simpa only [Subtype.range_coe_subtype] using X.isBasis_affineOpens
  apply TopCat.Sheaf.hom_ext P.presheaf
    ⟨(symmetricDegreeSheaf M n).presheaf, (symmetricDegreeSheaf M n).isSheaf⟩ hb
  intro U
  ext x
  apply symmetricDegreeInclusion_affine_injective M hM U n
  exact congrArg (fun f => f.val.app (op U.1) x) h

/-- The actual symmetric degree sheaf is finite locally free whenever
its input sheaf is. Affine tilde presentations and the canonical affine
section comparison reduce this to finite projective coefficient modules. -/
theorem symmetricDegreeSheaf_finiteLocallyFree (M : X.Modules)
    (hM : IsFiniteLocallyFreeModule M) (n : ℕ) :
    IsFiniteLocallyFreeModule (symmetricDegreeSheaf M n) := by
  apply isFiniteLocallyFreeModule_iff_on_affineOpens.mpr
  intro U
  obtain ⟨N, ⟨e⟩⟩ := symmetricDegreeSheaf_quasiCoherent M hM n U
  refine ⟨N, ?_, ⟨e⟩⟩
  let k : N ≅ ModuleCat.of Γ(X, U.1)
      (intrinsicDegreePiece Γ(X, U.1) (M.val.obj (op U.1)) n) :=
    affinePresentationSectionsIso U.property (symmetricDegreeSheaf M n) N e ≪≫
      (symmetricDegreeSheaf_affineSectionEquiv M hM U n).symm.toModuleIso
  exact finiteLocallyFree_of_moduleIso k.symm
    (intrinsicDegreePiece_finiteLocallyFree (symmetricDegree_affine_coefficients M hM U) n)

end SHIGURE.PolynomialRealizations
