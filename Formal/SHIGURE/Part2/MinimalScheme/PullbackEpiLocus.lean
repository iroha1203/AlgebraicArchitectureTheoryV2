import Formal.SHIGURE.Part2.MinimalScheme.EpiLocus
import Formal.SHIGURE.Part2.MinimalScheme.LocalSurjectivity
import Formal.SHIGURE.Part2.Schemes.QuasiCoherentPullback
import Mathlib.RingTheory.Localization.BaseChange

/-!
# Arbitrary pullback of the stalk-surjectivity locus

The affine comparison uses the actual localized coefficient map of a
tilde sheaf, followed by reflection of surjectivity along the induced
local homomorphism.  This supplies the arbitrary coefficient-change
step for the minimal open locus in Lemma 23.8.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Scheme.Modules SHIGURE.SchemeDescent TensorProduct
open scoped TensorProduct

noncomputable section
universe u

/-- API for the stalk comparison: localizing a linear map is conjugate to
its actual scalar extension along the localization map. -/
theorem localized_surjective_iff_baseChange {R M N : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (T : Submonoid R) :
    Function.Surjective (LocalizedModule.map T f) ↔
      Function.Surjective (f.baseChange (Localization T)) := by
  let eM := LocalizedModule.equivTensorProduct T M
  let eN := LocalizedModule.equivTensorProduct T N
  have comm (x : LocalizedModule T M) :
      f.baseChange (Localization T) (eM x) = eN (LocalizedModule.map T f x) := by
    induction x using LocalizedModule.induction_on with
    | _ m s =>
      simp only [eM, eN, LocalizedModule.equivTensorProduct_apply_mk,
        LinearMap.baseChange_tmul, LocalizedModule.map_mk]
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (eN.symm y)
    exact ⟨eM x, (comm x).trans (by rw [hx, eN.apply_symm_apply])⟩
  · intro h y
    obtain ⟨x, hx⟩ := h (eN y)
    refine ⟨eM.symm x, eN.injective ?_⟩
    rw [← comm, eM.apply_symm_apply, hx]

/-- API for Theorem 6.12 on affine charts: arbitrary pullback of a tilde
map with finite target has the same stalk epimorphism condition at a
point as the original map at its image point. -/
theorem epi_pullback_tilde_stalk_iff {R S : CommRingCat.{u}}
    (a : R ⟶ S) {M N : ModuleCat.{u} R} [Module.Finite R N]
    (g : M ⟶ N) (q : PrimeSpectrum.Top S) :
    Epi ((Scheme.Modules.toPresheaf (Spec S) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} q).map
        ((Scheme.Modules.pullback (Spec.map a)).map (tilde.map g))) ↔
    Epi ((Scheme.Modules.toPresheaf (Spec R) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} (q.comap a.hom)).map (tilde.map g)) := by
  letI : Algebra R S := a.hom.toAlgebra
  let p := q.comap a.hom
  haveI : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let F := Scheme.Modules.toPresheaf (Spec S) ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} q
  let e := Functor.isoWhiskerRight (tildePullbackIso a) F
  have hcompare : Epi (F.map ((pullback (Spec.map a)).map (tilde.map g))) ↔
      Epi (F.map (tilde.map ((ModuleCat.extendScalars a.hom).map g))) := by
    have naturality := e.hom.naturality g
    change Epi ((tilde.functor R ⋙ pullback (Spec.map a) ⋙ F).map g) ↔
      Epi ((ModuleCat.extendScalars a.hom ⋙ tilde.functor S ⋙ F).map g)
    rw [← epi_comp_iff_of_isIso _ (e.app N).hom]
    exact (iff_of_eq (congrArg Epi naturality)).trans
      (epi_comp_iff_of_epi (e.app M).hom _)
  change Epi (F.map ((pullback (Spec.map a)).map (tilde.map g))) ↔ _
  rw [hcompare, epi_tilde_stalk_iff, epi_tilde_stalk_iff,
    localized_surjective_iff_baseChange, localized_surjective_iff_baseChange]
  exact surjective_baseChange_atPrime_iff g.hom p q

/-- API for the affine-chart proof of Lemma 23.8: the actual pullback and
open-restriction functors commute along the square of affine charts. -/
private def affinePullbackRestrictIso {X Y : Scheme.{u}} (f : Y ⟶ X)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (inside : V ≤ f ⁻¹ᵁ U) :
    restrictFunctor hU.fromSpec ⋙ pullback (Spec.map (f.appLE U V inside)) ≅
      pullback f ⋙ restrictFunctor hV.fromSpec :=
  Functor.isoWhiskerRight (restrictFunctorIsoPullback hU.fromSpec)
      (pullback (Spec.map (f.appLE U V inside))) ≪≫
    pullbackComp (Spec.map (f.appLE U V inside)) hU.fromSpec ≪≫
    pullbackCongr (IsAffineOpen.SpecMap_appLE_fromSpec f hU hV inside) ≪≫
    (pullbackComp hV.fromSpec f).symm ≪≫
    Functor.isoWhiskerLeft (pullback f) (restrictFunctorIsoPullback hV.fromSpec).symm

/-- The stalk epimorphism locus of a map from a quasi-coherent module to
a finite locally free module pulls back along every scheme morphism.
The finiteness is that of Lemma 23.8; the scheme morphism is arbitrary. -/
theorem epi_pullback_stalk_iff {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : X.Modules} (g : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsFiniteLocallyFreeModule N) (y : Y) :
    Epi ((Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
      ((Scheme.Modules.pullback f).map g)) ↔
    Epi ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} (f y)).map g) := by
  have hxcover : f y ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨U, hyU⟩ := Opens.mem_iSup.mp hxcover
  have hyPreimage : y ∈ f ⁻¹ᵁ U.1 := hyU
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, inside⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hyPreimage (f ⁻¹ᵁ U.1).isOpen
  obtain ⟨q, rfl⟩ : ∃ q, hV.fromSpec q = y := by
    have : y ∈ Set.range hV.fromSpec := by
      rw [hV.range_fromSpec]
      exact hyV
    exact this
  let a := f.appLE U.1 V inside
  let p := q.comap a.hom
  have hp : U.property.fromSpec p = f (hV.fromSpec q) := by
    change (Spec.map a ≫ U.property.fromSpec) q = (hV.fromSpec ≫ f) q
    rw [IsAffineOpen.SpecMap_appLE_fromSpec f U.property hV inside]
  obtain ⟨A, ⟨eA⟩⟩ := hM U
  obtain ⟨B, hB, ⟨eB⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hN U
  letI := hB.finitePresentation
  let c : A ⟶ B := (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).preimage
    (eA.hom ≫ (restrictFunctor U.property.fromSpec).map g ≫ eB.inv)
  have hc : tilde.map c = eA.hom ≫ (restrictFunctor U.property.fromSpec).map g ≫ eB.inv :=
    (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).map_preimage _
  let F := Scheme.Modules.toPresheaf (Spec Γ(Y, V)) ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} q
  let e := Functor.isoWhiskerRight (affinePullbackRestrictIso f U.property hV inside) F
  have hcompare :
      Epi (F.map ((pullback (Spec.map a)).map ((restrictFunctor U.property.fromSpec).map g))) ↔
      Epi (F.map ((restrictFunctor hV.fromSpec).map ((pullback f).map g))) := by
    have naturality := e.hom.naturality g
    change Epi ((restrictFunctor U.property.fromSpec ⋙ pullback (Spec.map a) ⋙ F).map g) ↔
      Epi ((pullback f ⋙ restrictFunctor hV.fromSpec ⋙ F).map g)
    rw [← epi_comp_iff_of_isIso _ (e.app N).hom]
    exact (iff_of_eq (congrArg Epi naturality)).trans
      (epi_comp_iff_of_epi (e.app M).hom _)
  rw [← epi_restrict_stalk_iff hV.fromSpec ((pullback f).map g) q]
  change Epi (F.map ((restrictFunctor hV.fromSpec).map ((pullback f).map g))) ↔ _
  rw [← hcompare]
  have hsource : Epi (F.map ((pullback (Spec.map a)).map (tilde.map c))) ↔
      Epi (F.map ((pullback (Spec.map a)).map ((restrictFunctor U.property.fromSpec).map g))) := by
    rw [hc, Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      epi_comp_iff_of_epi, epi_comp_iff_of_isIso]
  rw [← hsource, epi_pullback_tilde_stalk_iff]
  rw [hc, Functor.map_comp, Functor.map_comp,
    epi_comp_iff_of_epi, epi_comp_iff_of_isIso]
  rw [epi_restrict_stalk_iff U.property.fromSpec g p, hp]

end
end SHIGURE.MinimalScheme
