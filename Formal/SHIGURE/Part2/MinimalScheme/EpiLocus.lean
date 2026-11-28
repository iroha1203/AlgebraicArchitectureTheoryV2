import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Formal.SHIGURE.Part2.Schemes.FiniteLocallyFreeAffineOpens
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.RingTheory.Support
import Mathlib.Algebra.Module.LocalizedModule.Exact

/-!
# Stalk epimorphisms of finite module sheaves

The comparisons in this file use actual affine tilde presentations and the
localization maps of their stalks. They support the open surjectivity
condition in the minimal realization construction.
-/

namespace SHIGURE.MinimalScheme

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Scheme.Modules SHIGURE.SchemeDescent

noncomputable section
universe u

variable {X Y : Scheme.{u}}

/-- Restriction to an open subscheme preserves and reflects the actual stalk epimorphism. -/
theorem epi_restrict_stalk_iff (f : Y ⟶ X) [IsOpenImmersion f]
    {M N : X.Modules} (g : M ⟶ N) (y : Y) :
    Epi ((Scheme.Modules.toPresheaf Y ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y).map
      ((Scheme.Modules.restrictFunctor f).map g)) ↔
    Epi ((Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (f y)).map g) := by
  let e := Scheme.Modules.restrictStalkNatIso f y
  change Epi ((restrictFunctor f ⋙ toPresheaf Y ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} y).map g) ↔ _
  have naturality := e.hom.naturality g
  rw [← epi_comp_iff_of_isIso _ (e.app N).hom]
  exact (iff_of_eq (congrArg Epi naturality)).trans (epi_comp_iff_of_epi (e.app M).hom _)

/-- The actual map of stalks of associated sheaves retains its coefficient-linear structure. -/
def tildeStalkLinearMap {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (x : PrimeSpectrum.Top R) :
    (tilde (R := R) M).presheaf.stalk x →ₗ[R] (tilde (R := R) N).presheaf.stalk x where
  __ := ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map (tilde.map (R := R) f).mapPresheaf).hom
  map_smul' r m := by
    letI : Module ((structurePresheafInCommRingCat R).stalk x)
        ((tilde M).presheaf.stalk x) :=
      inferInstanceAs (Module ((structurePresheafInCommRingCat R).stalk x)
        ↑(TopCat.Presheaf.stalk (moduleStructurePresheaf R M).presheaf x))
    letI : Module ((structurePresheafInCommRingCat R).stalk x)
        ((tilde N).presheaf.stalk x) :=
      inferInstanceAs (Module ((structurePresheafInCommRingCat R).stalk x)
        ↑(TopCat.Presheaf.stalk (moduleStructurePresheaf R N).presheaf x))
    obtain ⟨U, hx, s, rfl⟩ := (tilde (R := R) M).presheaf.germ_exist x m
    change ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map (tilde.map f).mapPresheaf)
      (StructureSheaf.toStalk R x r • ((tilde M).presheaf.germ U x hx s)) =
      StructureSheaf.toStalk R x r •
      (show (tilde (R := R) N).presheaf.stalk x from
        ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map (tilde.map (R := R) f).mapPresheaf)
          ((tilde (R := R) M).presheaf.germ U x hx s))
    rw [← StructureSheaf.algebraMap_germ_apply U x hx]
    erw [← (moduleStructurePresheaf R M).germ_smul x U hx
      (algebraMap R ((structureSheafInType R R).val.obj (op U)) r) s]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    erw [((tilde.map (R := R) f).val.app (op U)).hom.map_smul]
    erw [(moduleStructurePresheaf R N).germ_smul]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    rfl

/-- The actual stalk map is compatible with the canonical localization maps from coefficients. -/
theorem tildeStalkLinearMap_toStalk {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (x : PrimeSpectrum.Top R) :
    (tildeStalkLinearMap f x).comp (tilde.toStalk M x).hom =
      (tilde.toStalk N x).hom.comp f.hom := by
  ext m
  change ((TopCat.Presheaf.stalkFunctor Ab.{u} x).map (tilde.map f).mapPresheaf)
      ((tilde M).presheaf.germ ⊤ x trivial (StructureSheaf.toOpenₗ R M ⊤ m)) =
    (tilde N).presheaf.germ ⊤ x trivial (StructureSheaf.toOpenₗ R N ⊤ (f.hom m))
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  congr 1
  exact ConcreteCategory.congr_hom (tilde.toOpen_map_app f ⊤) m

/-- The actual stalk map is the localized coefficient map in the canonical stalk localization. -/
theorem tildeStalkLinearMap_eq_localizedMap {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (x : PrimeSpectrum.Top R) :
    tildeStalkLinearMap f x =
      IsLocalizedModule.map x.asIdeal.primeCompl (tilde.toStalk M x).hom
        (tilde.toStalk N x).hom f.hom := by
  apply IsLocalizedModule.linearMap_ext x.asIdeal.primeCompl (tilde.toStalk M x).hom
    (tilde.toStalk N x).hom
  rw [IsLocalizedModule.map_comp, tildeStalkLinearMap_toStalk]

/-- Surjectivity of the actual tilde stalk map is surjectivity of the localized coefficient map. -/
theorem epi_tilde_stalk_iff {R : CommRingCat.{u}} {M N : ModuleCat.{u} R}
    (f : M ⟶ N) (x : PrimeSpectrum.Top R) :
    Epi ((Scheme.Modules.toPresheaf (Spec R) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map (tilde.map f)) ↔
    Function.Surjective (LocalizedModule.map x.asIdeal.primeCompl f.hom) := by
  rw [AddCommGrpCat.epi_iff_surjective]
  change Function.Surjective (tildeStalkLinearMap f x) ↔ _
  rw [tildeStalkLinearMap_eq_localizedMap]
  let eM := IsLocalizedModule.iso x.asIdeal.primeCompl (tilde.toStalk M x).hom
  let eN := IsLocalizedModule.iso x.asIdeal.primeCompl (tilde.toStalk N x).hom
  have comm := IsLocalizedModule.map_iso_commute x.asIdeal.primeCompl
    (tilde.toStalk M x).hom (tilde.toStalk N x).hom f.hom
  constructor
  · intro h b
    obtain ⟨a, ha⟩ := h (eN b)
    refine ⟨eM.symm a, eN.injective ?_⟩
    have hc := LinearMap.congr_fun comm (eM.symm a)
    change IsLocalizedModule.map x.asIdeal.primeCompl (tilde.toStalk M x).hom
      (tilde.toStalk N x).hom f.hom (eM (eM.symm a)) =
      eN (LocalizedModule.map x.asIdeal.primeCompl f.hom (eM.symm a)) at hc
    rw [LinearEquiv.apply_symm_apply, ha] at hc
    exact hc.symm
  · intro h b
    obtain ⟨a, ha⟩ := h (eN.symm b)
    refine ⟨eM a, ?_⟩
    have hc := LinearMap.congr_fun comm a
    change IsLocalizedModule.map x.asIdeal.primeCompl (tilde.toStalk M x).hom
      (tilde.toStalk N x).hom f.hom (eM a) =
      eN (LocalizedModule.map x.asIdeal.primeCompl f.hom a) at hc
    rw [ha, LinearEquiv.apply_symm_apply] at hc
    exact hc

/-- The localized cokernel detects surjectivity of the actual localized coefficient map. -/
theorem localized_surjective_iff_notMem_support {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (p : PrimeSpectrum R) :
    Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl f) ↔
      p ∉ Module.support R (N ⧸ LinearMap.range f) := by
  let q := (LinearMap.range f).mkQ
  have exact : Function.Exact f q := by
    intro n
    change q n = 0 ↔ ∃ m, f m = n
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rfl
  have lexact := LocalizedModule.map_exact p.asIdeal.primeCompl f q exact
  have qsurj := LocalizedModule.map_surjective p.asIdeal.primeCompl q
    (Submodule.mkQ_surjective (LinearMap.range f))
  rw [Module.notMem_support_iff]
  constructor
  · intro hf
    apply subsingleton_of_forall_eq 0
    intro a
    obtain ⟨n, rfl⟩ := qsurj a
    exact (lexact n).mpr (hf n)
  · intro hc n
    letI := hc
    exact (lexact n).mp (Subsingleton.elim _ _)

/-- A finite target makes surjectivity of localized coefficient maps an open condition. -/
theorem isOpen_localized_surjective {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (f : M →ₗ[R] N) :
    IsOpen {p : PrimeSpectrum R |
      Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl f)} := by
  have e : {p : PrimeSpectrum R |
      Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl f)} =
      (Module.support R (N ⧸ LinearMap.range f))ᶜ := by
    ext p
    exact localized_surjective_iff_notMem_support f p
  rw [e, Module.support_eq_zeroLocus]
  exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl

/-- Actual stalks preserve epimorphisms between quasi-coherent module sheaves. -/
theorem epi_moduleStalk_of_epi {M N : X.Modules} (g : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsQuasiCoherentModule N) [Epi g] (x : X) :
    Epi ((Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} x).map g) := by
  have hxcover : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp hxcover
  obtain ⟨p, rfl⟩ : ∃ p, U.property.fromSpec p = x := by
    have : x ∈ Set.range U.property.fromSpec := by
      rw [U.property.range_fromSpec]
      exact hxU
    exact this
  obtain ⟨A, ⟨eA⟩⟩ := hM U
  obtain ⟨B, ⟨eB⟩⟩ := hN U
  let c : A ⟶ B := (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).preimage
    (eA.hom ≫ (restrictFunctor U.property.fromSpec).map g ≫ eB.inv)
  have hc : tilde.map c = eA.hom ≫ (restrictFunctor U.property.fromSpec).map g ≫ eB.inv :=
    (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).map_preimage _
  have hcEpi : Epi (tilde.map c) := by
    rw [hc]
    infer_instance
  have cEpi : Epi c := (tilde.functor Γ(X, U.1)).epi_of_epi_map hcEpi
  have hsurj := (ModuleCat.epi_iff_surjective c).mp cEpi
  have hloc := LocalizedModule.map_surjective p.asIdeal.primeCompl c.hom hsurj
  have hstalk := (epi_tilde_stalk_iff c p).mpr hloc
  rw [hc, Functor.map_comp, Functor.map_comp,
    epi_comp_iff_of_epi, epi_comp_iff_of_isIso] at hstalk
  exact (epi_restrict_stalk_iff U.property.fromSpec g p).mp hstalk

/-- Finite locally free targets make the actual stalk-epimorphism locus open. -/
theorem isOpen_moduleStalk_epi {M N : X.Modules} (g : M ⟶ N)
    (hM : IsQuasiCoherentModule M) (hN : IsFiniteLocallyFreeModule N) :
    IsOpen {x : X | Epi ((Scheme.Modules.toPresheaf X ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map g)} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  have hxcover : x ∈ (⨆ U : X.affineOpens, (U : X.Opens)) := by
    rw [iSup_affineOpens_eq_top]; trivial
  obtain ⟨U, hxU⟩ := Opens.mem_iSup.mp hxcover
  obtain ⟨p, hp⟩ : ∃ p, U.property.fromSpec p = x := by
    have : x ∈ Set.range U.property.fromSpec := by
      rw [U.property.range_fromSpec]
      exact hxU
    exact this
  obtain ⟨A, ⟨eA⟩⟩ := hM U
  obtain ⟨B, hB, ⟨eB⟩⟩ := isFiniteLocallyFreeModule_iff_on_affineOpens.mp hN U
  let c : A ⟶ B := (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).preimage
    (eA.hom ≫ (restrictFunctor U.property.fromSpec).map g ≫ eB.inv)
  have hc : tilde.map c = eA.hom ≫ (restrictFunctor U.property.fromSpec).map g ≫ eB.inv :=
    (tilde.fullyFaithfulFunctor (R := Γ(X, U.1))).map_preimage _
  have test (p : PrimeSpectrum.Top Γ(X, U.1)) :
      Epi ((Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u}
        (U.property.fromSpec p)).map g) ↔
      Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl c.hom) := by
    rw [← epi_restrict_stalk_iff U.property.fromSpec g p]
    rw [← epi_tilde_stalk_iff c p]
    rw [hc, Functor.map_comp, Functor.map_comp]
    rw [epi_comp_iff_of_epi, epi_comp_iff_of_isIso]
  letI := hB.finitePresentation
  let V := {p : PrimeSpectrum.Top Γ(X, U.1) |
    Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl c.hom)}
  have hV : IsOpen V := isOpen_localized_surjective c.hom
  refine ⟨U.property.fromSpec '' V, ?_, U.property.fromSpec.isOpenEmbedding.isOpenMap V hV, ?_⟩
  · rintro y ⟨p, hp, rfl⟩
    exact (test p).mpr hp
  · exact ⟨p, (test p).mp (hp ▸ hx), hp⟩

end
end SHIGURE.MinimalScheme
