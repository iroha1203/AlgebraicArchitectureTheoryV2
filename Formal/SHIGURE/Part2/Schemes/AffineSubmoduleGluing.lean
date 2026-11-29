import Formal.SHIGURE.Part2.Schemes.AffineModuleSections
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! # Gluing affine submodules of a quasi-coherent module

The input consists of submodules of the actual affine sections, stable under
restriction, whose principal restrictions are their localized spans. The
result is an actual quasi-coherent submodule sheaf, with its original
inclusion and its original affine section submodules.

## Implementation notes

Membership on an arbitrary open is tested on all affine subopens. This makes
restriction and the inclusion actual subtype maps. The sheaf condition is proved
from principal localization by a radical-ideal argument, rather than assumed
as effectivity data or restricted to schemes with affine intersections.
-/

namespace SHIGURE.SchemeDescent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Scheme.Modules

noncomputable section
universe u

variable {X : Scheme.{u}} (C : X.Modules)

/-- Affine submodules with their genuine section-restriction laws. -/
structure AffineSubmoduleData where
  /-- The prescribed submodule of the ambient's original affine sections. -/
  submodule (U : X.affineOpens) : Submodule Γ(X, U.1) (C.val.obj (op U.1))
  /-- Actual restrictions preserve the prescribed submodules. -/
  restriction (U V : X.affineOpens) (inside : V.1 ≤ U.1)
    (x : C.val.obj (op U.1)) : x ∈ submodule U →
      C.val.map (homOfLE inside).op x ∈ submodule V
  /-- Principal restriction gives the localized span of the original submodule. -/
  principal (U : X.affineOpens) (r : Γ(X, U.1)) :
    Submodule.span Γ(X, X.basicOpen r)
      ((fun x : C.val.obj (op U.1) =>
        C.val.map (homOfLE (X.basicOpen_le r)).op x) '' (submodule U : Set _)) =
      submodule (X.affineBasicOpen r)

namespace AffineSubmoduleData

variable {C} (D : AffineSubmoduleData C)

/-- Sections whose restrictions belong to every prescribed affine submodule. -/
def sections (W : X.Opens) : Submodule Γ(X, W) (C.val.obj (op W)) where
  carrier := {x | ∀ (V : X.affineOpens) (inside : V.1 ≤ W),
    C.val.map (homOfLE inside).op x ∈ D.submodule V}
  zero_mem' := by intro V inside; simp
  add_mem' := by
    intro x y hx hy V inside
    simpa using (D.submodule V).add_mem (hx V inside) (hy V inside)
  smul_mem' := by
    intro r x hx V inside
    change C.presheaf.map (homOfLE inside).op (r • x) ∈ D.submodule V
    rw [C.map_smul]
    exact (D.submodule V).smul_mem (X.presheaf.map (homOfLE inside).op r) (hx V inside)

/-- Membership in the constructed section submodule is precisely the original
affine membership tests. This is the public API for additional algebra operations. -/
theorem mem_sections_iff (W : X.Opens) (x : C.val.obj (op W)) :
    x ∈ D.sections W ↔ ∀ (V : X.affineOpens) (inside : V.1 ≤ W),
      C.val.map (homOfLE inside).op x ∈ D.submodule V := Iff.rfl

/-- Affine sections recover the specified submodule, before any gluing choice. -/
theorem sections_affine (U : X.affineOpens) : D.sections U.1 = D.submodule U := by
  ext x
  constructor
  · intro hx
    have h := hx U le_rfl
    have e : (homOfLE (le_rfl : U.1 ≤ U.1)).op = 𝟙 (op U.1) := Subsingleton.elim _ _
    change C.presheaf.map (homOfLE (le_rfl : U.1 ≤ U.1)).op x ∈ D.submodule U at h
    rw [e, C.presheaf.map_id] at h
    exact h
  · intro hx V inside
    exact D.restriction U V inside x hx

/-- Restriction preserves membership in the prescribed submodule because every smaller affine
membership test factors through the original open. -/
private theorem sections_restriction {W V : X.Opens} (inside : V ≤ W)
    (x : C.val.obj (op W)) (hx : x ∈ D.sections W) :
    C.val.map (homOfLE inside).op x ∈ D.sections V := by
  intro T lower
  have h := hx T (lower.trans inside)
  have e : (homOfLE inside).op ≫ (homOfLE lower).op =
      (homOfLE (lower.trans inside)).op := Subsingleton.elim _ _
  rw [← PresheafOfModules.map_comp_apply, e]
  exact h

/-- The presheaf of submodules defined by the original affine membership tests. -/
def presheaf : X.PresheafOfModules where
  obj W := ModuleCat.of _ (D.sections W.unop)
  map {W V} f := ModuleCat.ofHom
    (X := ModuleCat.of (X.ringCatSheaf.val.obj W) (D.sections W.unop))
    (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.val.map f).hom).obj
      (ModuleCat.of (X.ringCatSheaf.val.obj V) (D.sections V.unop)))
    { toFun := fun x => ⟨C.val.map f x.1,
        D.sections_restriction f.unop.le x.1 x.2⟩
      map_add' := by intro x y; apply Subtype.ext; exact (C.val.map f).hom.map_add x.1 y.1
      map_smul' := by intro r x; apply Subtype.ext; exact C.val.map_smul f r x.1 }
  map_id W := by
    ext x
    apply Subtype.ext
    change C.presheaf.map (𝟙 W) x.1 = x.1
    rw [C.presheaf.map_id]
    rfl
  map_comp f g := by ext x; apply Subtype.ext; exact C.val.map_comp_apply f g x.1

/-- The original subtype inclusion, as a map of module presheaves. -/
def presheafInclusion : D.presheaf ⟶ C.val where
  app W := ModuleCat.ofHom (D.sections W.unop).subtype
  naturality _ := by ext x; rfl

/-- Membership in a localized submodule can be cleared by one denominator. -/
theorem exists_smul_mem_of_mem_localizedSpan
    {R S M N : Type u} [CommRing R] [CommRing S] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] [Algebra R S]
    [Module S N] [IsScalarTower R S N] (p : Submonoid R)
    [IsLocalization p S] (f : M →ₗ[R] N) [IsLocalizedModule p f]
    (J : Submodule R M) (x : M)
    (hx : f x ∈ Submodule.span S (f '' (J : Set M))) :
    ∃ s : p, (s : R) • x ∈ J := by
  rw [← Submodule.localized'_eq_span S p f J] at hx
  obtain ⟨m, hm, s, hs⟩ := hx
  rw [← IsLocalizedModule.mk'_one p f x, IsLocalizedModule.mk'_eq_mk'_iff] at hs
  obtain ⟨t, ht⟩ := hs
  refine ⟨t * s, ?_⟩
  have hmem := J.smul_mem (t : R) hm
  have ht' : (t : R) • ((s : R) • x) = (t : R) • m := by
    simpa only [Submonoid.smul_def, one_smul] using ht
  simpa only [Submonoid.coe_mul, mul_smul] using ht'.symm ▸ hmem

/-- Principal-open membership implies membership after multiplying by a power. -/
theorem exists_pow_smul_mem (qc : IsQuasiCoherentModule C)
    (U : X.affineOpens) (r : Γ(X, U.1)) (x : C.val.obj (op U.1))
    (hx : C.val.map (homOfLE (X.basicOpen_le r)).op x ∈
      D.submodule (X.affineBasicOpen r)) :
    ∃ n : ℕ, r ^ n • x ∈ D.submodule U := by
  let f := (X.ringCatSheaf.val.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : Algebra Γ(X, U.1) Γ(X, X.basicOpen r) := f.toAlgebra
  letI : IsLocalization (Submonoid.powers r) Γ(X, X.basicOpen r) :=
    U.property.isLocalization_basicOpen r
  let m := (C.val.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : IsLocalizedModule (Submonoid.powers r) m := affineSections_localize U.property C (qc U) r
  letI : IsScalarTower Γ(X, U.1) Γ(X, X.basicOpen r)
      ((ModuleCat.restrictScalars f).obj (C.val.obj (op (X.basicOpen r)))) :=
    .of_algebraMap_smul fun _ _ => rfl
  have h : m x ∈ Submodule.span Γ(X, X.basicOpen r) (m '' (D.submodule U : Set _)) := by
    rw [D.principal U r]
    exact hx
  obtain ⟨s, hs⟩ := exists_smul_mem_of_mem_localizedSpan
    (R := Γ(X, U.1)) (S := Γ(X, X.basicOpen r))
    (N := (ModuleCat.restrictScalars f).obj (C.val.obj (op (X.basicOpen r))))
    (Submonoid.powers r) m (D.submodule U) x h
  obtain ⟨n, hn⟩ := s.property
  exact ⟨n, by simpa only [← hn] using hs⟩

/-- Affine membership is local on the underlying topological space. This is
proved from the localization equations; it is not extra gluing input. -/
theorem mem_of_locally_mem (qc : IsQuasiCoherentModule C)
    (U : X.affineOpens) (x : C.val.obj (op U.1))
    (locally : ∀ p : U.1, ∃ (V : X.affineOpens) (inside : V.1 ≤ U.1),
      p.1 ∈ V.1 ∧ C.val.map (homOfLE inside).op x ∈ D.submodule V) :
    x ∈ D.submodule U := by
  let A : Ideal Γ(X, U.1) :=
    (D.submodule U).comap (LinearMap.toSpanSingleton Γ(X, U.1) _ x)
  have covers : U.1 ≤ ⨆ f : (A.radical : Set Γ(X, U.1)), X.basicOpen f.1 := by
    intro p hp
    obtain ⟨V, inside, hpV, hxV⟩ := locally ⟨p, hp⟩
    obtain ⟨r, hrV, hpr⟩ := U.property.exists_basicOpen_le ⟨p, hpV⟩ hp
    have hxr := D.restriction V (X.affineBasicOpen r) hrV _ hxV
    have heq : (homOfLE inside).op ≫ (homOfLE hrV).op =
        (homOfLE (X.basicOpen_le r)).op := Subsingleton.elim _ _
    rw [← PresheafOfModules.map_comp_apply, heq] at hxr
    obtain ⟨n, hn⟩ := D.exists_pow_smul_mem qc U r x hxr
    have hrA : r ∈ A.radical := ⟨n, hn⟩
    exact Opens.mem_iSup.mpr ⟨⟨r, hrA⟩, hpr⟩
  have hrad : A.radical = ⊤ := by
    have hspan := U.property.self_le_iSup_basicOpen_iff.mp covers
    simpa only [Ideal.span_eq] using hspan
  have hA : A = ⊤ := Ideal.radical_eq_top.mp hrad
  have hone : (1 : Γ(X, U.1)) ∈ A := by rw [hA]; exact Submodule.mem_top
  change (1 : Γ(X, U.1)) • x ∈ D.submodule U at hone
  simpa only [one_smul] using hone

/-- A section glued in the ambient sheaf satisfies the submodule tests when its restrictions do;
membership is checked on affine neighborhoods inside the cover. -/
private theorem sections_glue_mem (qc : IsQuasiCoherentModule C)
    {ι : Type u} (W : ι → X.Opens)
    (sf : ∀ i, D.presheaf.obj (op (W i))) (s : Γ(C, ⨆ i, W i))
    (hs : ∀ i, C.presheaf.map (Opens.leSupr W i).op s = (sf i).1) :
    s ∈ D.sections (⨆ i, W i) := by
  intro V inside
  apply D.mem_of_locally_mem qc V (C.val.map (homOfLE inside).op s)
  intro p
  obtain ⟨i, hpi⟩ := Opens.mem_iSup.mp (inside p.property)
  obtain ⟨_, ⟨T, hT, rfl⟩, hpT, hTin⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show p.1 ∈ V.1 ⊓ W i from ⟨p.property, hpi⟩) (V.1 ⊓ W i).isOpen
  have hTV : T ≤ V.1 := hTin.trans inf_le_left
  have hTWi : T ≤ W i := hTin.trans inf_le_right
  refine ⟨⟨T, hT⟩, hTV, hpT, ?_⟩
  have member := (sf i).property ⟨T, hT⟩ hTWi
  have equation :
      C.presheaf.map (homOfLE hTV).op (C.presheaf.map (homOfLE inside).op s) =
        C.presheaf.map (homOfLE hTWi).op (sf i).1 := by
    rw [← hs i]
    rw [← AddCommGrpCat.comp_apply, ← AddCommGrpCat.comp_apply,
      ← C.presheaf.map_comp, ← C.presheaf.map_comp]
    exact congrArg (fun f => C.presheaf.map f s) (Subsingleton.elim _ _)
  change C.presheaf.map (homOfLE hTV).op (C.presheaf.map (homOfLE inside).op s) ∈
    D.submodule ⟨T, hT⟩
  rw [equation]
  exact member

/-- Compatible submodule sections glue in the ambient sheaf, their amalgamation remains in the
submodule, and ambient uniqueness gives uniqueness there. -/
private theorem presheaf_isSheaf (qc : IsQuasiCoherentModule C) :
    TopCat.Presheaf.IsSheaf D.presheaf.presheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).2
  intro ι W sf compatible
  let ambient (i : ι) : Γ(C, W i) := (sf i).1
  have comp : TopCat.Presheaf.IsCompatible C.presheaf W ambient := by
    intro i j
    exact congrArg Subtype.val (compatible i j)
  obtain ⟨s, hs, unique⟩ := C.isSheaf.isSheafUniqueGluing W ambient comp
  refine ⟨⟨s, D.sections_glue_mem qc W sf s hs⟩, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    exact hs i
  · intro t ht
    apply Subtype.ext
    exact unique t.1 (fun i => congrArg Subtype.val (ht i))

/-- The actual sheaf of modules constructed from the affine submodules. -/
def module (qc : IsQuasiCoherentModule C) : X.Modules :=
  ⟨D.presheaf, D.presheaf_isSheaf qc⟩

/-- The constructed module is quasi-coherent. The principal submodule maps
are mathlib's localized-submodule maps after the given span equality. -/
theorem quasiCoherent (qc : IsQuasiCoherentModule C) :
    IsQuasiCoherentModule (D.module qc) := by
  intro U
  apply (hasTildeOn_iff_affineSections_localize U.property (D.module qc)).2
  intro r
  let V := X.affineBasicOpen r
  let a := (X.ringCatSheaf.val.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : Algebra Γ(X, U.1) Γ(X, V.1) := a.toAlgebra
  letI : IsLocalization (Submonoid.powers r) Γ(X, V.1) :=
    U.property.isLocalization_basicOpen r
  letI : Module Γ(X, U.1) (C.val.obj (op V.1)) := Module.compHom _ a
  letI : IsScalarTower Γ(X, U.1) Γ(X, V.1) (C.val.obj (op V.1)) :=
    .of_algebraMap_smul fun _ _ => rfl
  let N := (ModuleCat.restrictScalars a).obj (C.val.obj (op V.1))
  let m : C.val.obj (op U.1) →ₗ[Γ(X, U.1)] N :=
    (C.val.map (homOfLE (X.basicOpen_le r)).op).hom
  letI : IsScalarTower Γ(X, U.1) Γ(X, V.1) N :=
    .of_algebraMap_smul fun _ _ => rfl
  letI : IsLocalizedModule (Submonoid.powers r) m :=
    affineSections_localize U.property C (qc U) r
  let J := D.sections U.1
  let K := D.sections V.1
  have span : Submodule.span Γ(X, V.1) (m '' (J : Set _)) = K := by
    change Submodule.span Γ(X, V.1) (m '' (D.sections U.1 : Set _)) = D.sections V.1
    rw [D.sections_affine U, D.sections_affine V]
    exact D.principal U r
  have equal : J.localized₀ (Submonoid.powers r) m = K.restrictScalars Γ(X, U.1) := by
    rw [← Submodule.restrictScalars_localized' Γ(X, V.1) (Submonoid.powers r) m J,
      Submodule.localized'_eq_span, span]
  let e := LinearEquiv.ofEq _ _ equal
  have localized := IsLocalizedModule.of_linearEquiv (Submonoid.powers r)
    (J.toLocalized₀ (Submonoid.powers r) m) e
  have maps : ((D.module qc).val.map (homOfLE (X.basicOpen_le r)).op).hom =
      e.toLinearMap.comp (J.toLocalized₀ (Submonoid.powers r) m) := by
    ext x
    rfl
  rw [maps]
  exact localized

/-- The constructed sheaf has its actual subtype inclusion into the ambient. -/
def inclusion (qc : IsQuasiCoherentModule C) : D.module qc ⟶ C :=
  ⟨D.presheafInclusion⟩

/-- Applying the constructed inclusion reads the original ambient section. -/
theorem inclusion_app (qc : IsQuasiCoherentModule C) (W : X.Opens)
    (x : (D.module qc).val.obj (op W)) :
    (D.inclusion qc).val.app (op W) x = x.1 := rfl

/-- The inclusion is a monomorphism in the native category of module sheaves. -/
instance inclusion_mono (qc : IsQuasiCoherentModule C) : Mono (D.inclusion qc) := by
  constructor
  intro Z f g h
  apply Scheme.Modules.hom_ext
  intro W
  ext x
  apply Subtype.ext
  exact congrArg (fun k : Z ⟶ C => k.app W x) h

/-- The coefficient comparison recovers the original prescribed submodule. -/
def affineSectionsIso (qc : IsQuasiCoherentModule C) (U : X.affineOpens) :
    (D.module qc).val.obj (op U.1) ≅ ModuleCat.of Γ(X, U.1) (D.submodule U) :=
  (LinearEquiv.ofEq _ _ (D.sections_affine U)).toModuleIso

/-- In the recovered affine coordinates, inclusion is the original submodule inclusion. -/
theorem affineSectionsIso_inclusion (qc : IsQuasiCoherentModule C) (U : X.affineOpens) :
    (D.affineSectionsIso qc U).inv ≫ (D.inclusion qc).val.app (op U.1) =
      ModuleCat.ofHom (D.submodule U).subtype := by
  ext x
  rfl

end AffineSubmoduleData
end
end SHIGURE.SchemeDescent
