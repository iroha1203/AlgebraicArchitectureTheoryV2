import Formal.SHIGURE.Part2.MinimalScheme.EpiLocus
import Formal.SHIGURE.Part2.Schemes.ConstantRank
import Formal.SHIGURE.Part2.Schemes.ModuleTensorComparisons
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Epimorphisms between finite locally free sheaves of equal rank

The coefficient map is checked over every local ring, where finite flat
modules are free and equal stalk ranks identify their dimensions. The
Orzech property makes a surjection between such modules injective. Actual
affine tilde presentations then detect invertibility of the sheaf map.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open Scheme.Modules

noncomputable section
universe u

/-- API for finite locally free coefficient modules: a surjection between
modules with identical stalk ranks is bijective, including the zero ring. -/
theorem bijective_of_surjective_of_finiteLocallyFree_of_rankAtStalk_eq
    {R M N : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hM : CoefficientDescent.FiniteLocallyFree R M)
    (hN : CoefficientDescent.FiniteLocallyFree R N)
    (ranks : Module.rankAtStalk (R := R) M = Module.rankAtStalk (R := R) N)
    (surjective : Function.Surjective f) : Function.Bijective f := by
  letI := hM.finitePresentation
  letI := hN.finitePresentation
  letI := hM.flat
  letI := hN.flat
  have locally (p : PrimeSpectrum R) :
      Function.Injective (LocalizedModule.map p.asIdeal.primeCompl f) := by
    let Rp := Localization.AtPrime p.asIdeal
    let Mp := LocalizedModule p.asIdeal.primeCompl M
    let Np := LocalizedModule p.asIdeal.primeCompl N
    letI : Module.Free Rp Mp := Module.free_of_flat_of_isLocalRing
    letI : Module.Free Rp Np := Module.free_of_flat_of_isLocalRing
    let fp : Mp →ₗ[Rp] Np :=
      (LocalizedModule.map p.asIdeal.primeCompl f).extendScalarsOfIsLocalization
        p.asIdeal.primeCompl Rp
    have equal : Module.finrank Rp Mp = Module.finrank Rp Np := congrFun ranks p
    obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq equal
    exact OrzechProperty.injective_of_surjective_of_injective e.toLinearMap fp e.injective
      (LocalizedModule.map_surjective p.asIdeal.primeCompl f surjective)
  refine ⟨fun x y equal => ?_, surjective⟩
  apply Module.eq_of_localization_maximal
    (fun (P : Ideal R) [P.IsMaximal] => LocalizedModule P.primeCompl M)
    (fun (P : Ideal R) [P.IsMaximal] => LocalizedModule.mkLinearMap P.primeCompl M)
  intro P hP
  apply locally ⟨P, hP.isPrime⟩
  simpa only [LocalizedModule.mkLinearMap_apply, LocalizedModule.map_mk] using
    congrArg (LocalizedModule.mkLinearMap P.primeCompl N) equal

/-- Basis-locus API: an epimorphism between actual finite locally free
module sheaves of the same prescribed rank is invertible. Finite local
freeness and rank are the hypotheses from Definition 6.1. -/
theorem isIso_of_epi_of_finiteLocallyFreeOfRank {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) [Epi f] {n : ℕ}
    (hM : IsFiniteLocallyFreeOfRank M n) (hN : IsFiniteLocallyFreeOfRank N n) :
    IsIso f := by
  apply moduleMap_isIso_of_affineNeighborhoods
  intro x
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top X).ge (Set.mem_univ x))
  refine ⟨U, hxU, ?_⟩
  obtain ⟨A, finiteA, ⟨eA⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hM.1 U
  obtain ⟨B, finiteB, ⟨eB⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hN.1 U
  let c : A ⟶ B := (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).preimage
    (eA.hom ≫ (restrictFunctor U.property.fromSpec).map f ≫ eB.inv)
  have hc : tilde.map c = eA.hom ≫ (restrictFunctor U.property.fromSpec).map f ≫ eB.inv :=
    (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).map_preimage _
  have hcEpi : Epi (tilde.map c) := by
    rw [hc]
    infer_instance
  have cEpi : Epi c := (tilde.functor Γ(X, U.1)).epi_of_epi_map hcEpi
  have ranks : Module.rankAtStalk (R := Γ(X, U.1)) A = Module.rankAtStalk (R := Γ(X, U.1)) B := by
    funext p
    exact ((hM.2 U).rank A eA p).trans ((hN.2 U).rank B eB p).symm
  have bijective := bijective_of_surjective_of_finiteLocallyFree_of_rankAtStalk_eq
    c.hom finiteA finiteB ranks ((ModuleCat.epi_iff_surjective c).mp cEpi)
  letI : IsIso c := (ConcreteCategory.isIso_iff_bijective c).mpr bijective
  haveI : IsIso (tilde.map c) := (tilde.functor Γ(X, U.1)).map_isIso c
  have recover : (restrictFunctor U.property.fromSpec).map f =
      eA.inv ≫ tilde.map c ≫ eB.hom := by
    rw [hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [recover]
  infer_instance

end
end SHIGURE.MinimalScheme
