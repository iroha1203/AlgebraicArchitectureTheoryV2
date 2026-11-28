import Formal.SHIGURE.Part2.Marked.AffineMarkedComparison
import Formal.SHIGURE.Part2.Marked.AffineMarkedRestriction
import Formal.SHIGURE.Part2.Marked.SheafChartComparison
import Formal.SHIGURE.Part2.Marked.SchemeChartGluing
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Actual affine section coordinates for a marked scheme chart

A global selected basis supplies its actual bases on every affine open.
The original affine section realization then determines a point of the
unchanged quotient chart, retaining its primitive operations and marking.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped TensorProduct
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- Compatible coefficient maps on all affine opens form the natural
transformation from the constant coefficient presheaf to the structure
sheaf, restricted to the actual affine basis. -/
private def affineBasisRingNat (T : Scheme.{u}) (B : CommRingCat.{u})
    (f : ∀ U : T.affineOpens, B ⟶ Γ(T, U.1))
    (compatible : ∀ (U V : T.affineOpens) (inside : V.1 ≤ U.1),
      f U ≫ T.presheaf.map (homOfLE inside).op = f V) :
    (inducedFunctor (fun U : T.affineOpens => U.1)).op ⋙
        (Functor.const T.Opensᵒᵖ).obj B ⟶
      (inducedFunctor (fun U : T.affineOpens => U.1)).op ⋙ T.presheaf where
  app U := f U.unop
  naturality U V i := by
    change 𝟙 B ≫ f V.unop = f U.unop ≫ T.presheaf.map i.unop.hom.op
    rw [Category.id_comp]
    exact (compatible U.unop V.unop (leOfHom i.unop.hom)).symm

/-- Compatible ring maps on the affine basis extend over the actual
structure sheaf of the whole test scheme. No quasi-compactness is used. -/
private def affineBasisRingNatExt (T : Scheme.{u}) (B : CommRingCat.{u})
    (f : ∀ U : T.affineOpens, B ⟶ Γ(T, U.1))
    (compatible : ∀ (U V : T.affineOpens) (inside : V.1 ≤ U.1),
      f U ≫ T.presheaf.map (homOfLE inside).op = f V) :
    (Functor.const T.Opensᵒᵖ).obj B ⟶ T.presheaf :=
  TopCat.Sheaf.restrictHomEquivHom _ T.sheaf
    (show TopologicalSpace.Opens.IsBasis (Set.range (fun U : T.affineOpens => U.1)) by
      simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using T.isBasis_affineOpens)
    (affineBasisRingNat T B f compatible)

/-- Affine-basis ring maps give a genuine map into the global sections,
by the existing sheaf extension on a topological basis. -/
def affineBasisRingHom (T : Scheme.{u}) (B : CommRingCat.{u})
    (f : ∀ U : T.affineOpens, B ⟶ Γ(T, U.1))
    (compatible : ∀ (U V : T.affineOpens) (inside : V.1 ≤ U.1),
      f U ≫ T.presheaf.map (homOfLE inside).op = f V) : B ⟶ Γ(T, ⊤) :=
  (affineBasisRingNatExt T B f compatible).app (.op ⊤)

/-- The extended ring map recovers the original maps on every affine
open under the actual structure-sheaf restriction map. -/
theorem affineBasisRingHom_restrict (T : Scheme.{u}) (B : CommRingCat.{u})
    (f : ∀ U : T.affineOpens, B ⟶ Γ(T, U.1))
    (compatible : ∀ (U V : T.affineOpens) (inside : V.1 ≤ U.1),
      f U ≫ T.presheaf.map (homOfLE inside).op = f V) (U : T.affineOpens) :
    affineBasisRingHom T B f compatible ≫
      T.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op = f U := by
  let α := affineBasisRingNatExt T B f compatible
  have naturality := α.naturality (homOfLE (show U.1 ≤ ⊤ from le_top)).op
  change 𝟙 B ≫ α.app (.op U.1) = α.app (.op ⊤) ≫ _ at naturality
  rw [Category.id_comp] at naturality
  exact naturality.symm.trans (TopCat.Sheaf.extend_hom_app _ T.sheaf
    (show TopologicalSpace.Opens.IsBasis (Set.range (fun U : T.affineOpens => U.1)) by
      simpa only [Subtype.range_coe_subtype, Set.setOf_mem_eq] using T.isBasis_affineOpens)
    (affineBasisRingNat T B f compatible) U)

/-- Maps into global sections are detected on every actual affine open
of the test scheme, by separation of the structure sheaf. -/
theorem globalRingHom_eq_of_affine_restrict (T : Scheme.{u}) (B : CommRingCat.{u})
    (f g : B ⟶ Γ(T, ⊤))
    (equal : ∀ U : T.affineOpens,
      f ≫ T.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op =
        g ≫ T.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op) : f = g := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  apply moduleSections_eq_of_locally_eq (SheafOfModules.unit T.ringCatSheaf)
  intro x _
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top T).ge (Set.mem_univ x))
  exact ⟨U.1, le_top, hxU, ConcreteCategory.congr_hom (equal U) r⟩

/-- The affine-basis extension is the unique global coefficient map
which recovers each of the specified actual affine-open maps. -/
theorem affineBasisRingHom_unique (T : Scheme.{u}) (B : CommRingCat.{u})
    (f : ∀ U : T.affineOpens, B ⟶ Γ(T, U.1))
    (compatible : ∀ (U V : T.affineOpens) (inside : V.1 ≤ U.1),
      f U ≫ T.presheaf.map (homOfLE inside).op = f V)
    (g : B ⟶ Γ(T, ⊤))
    (restricts : ∀ U : T.affineOpens,
      g ≫ T.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op = f U) :
    affineBasisRingHom T B f compatible = g := by
  apply globalRingHom_eq_of_affine_restrict T B
  intro U
  rw [affineBasisRingHom_restrict, restricts]

/-- A compatible affine-basis family which preserves the original base
coefficients still preserves them after extending to the whole scheme. -/
theorem affineBasisRingHom_scalar (T : Scheme.{u}) (B : CommRingCat.{u})
    (c : k →+* B) (b : T ⟶ Spec (CommRingCat.of k))
    (f : ∀ U : T.affineOpens, B ⟶ Γ(T, U.1))
    (compatible : ∀ (U V : T.affineOpens) (inside : V.1 ≤ U.1),
      f U ≫ T.presheaf.map (homOfLE inside).op = f V)
    (scalar : ∀ (U : T.affineOpens) (r : k), f U (c r) = sectionBaseMap b U.1 r) :
    (affineBasisRingHom T B f compatible).hom.comp c =
      schemeSpecRingHom (CommRingCat.of k) b := by
  apply RingHom.ext
  intro r
  apply moduleSections_eq_of_locally_eq (SheafOfModules.unit T.ringCatSheaf)
  intro x _
  obtain ⟨U, hxU⟩ := TopologicalSpace.Opens.mem_iSup.mp
    ((iSup_affineOpens_eq_top T).ge (Set.mem_univ x))
  refine ⟨U.1, le_top, hxU, ?_⟩
  exact (ConcreteCategory.congr_hom (affineBasisRingHom_restrict T B f compatible U) (c r)).trans
    (scalar U r)

/-- The standard spectrum/global-sections adjunction turns an actual
global coefficient map into a morphism of test schemes. -/
def schemePointOfRingHom (T : Scheme.{u}) (B : CommRingCat.{u}) (f : B ⟶ Γ(T, ⊤)) :
    T ⟶ Spec B := (ΓSpec.adjunction.homEquiv T (.op B)) f.op

/-- Reading the coefficient map of the adjunction-produced scheme point
recovers the original global coefficient map. -/
theorem schemeSpecRingHom_schemePointOfRingHom (T : Scheme.{u}) (B : CommRingCat.{u})
    (f : B ⟶ Γ(T, ⊤)) :
    schemeSpecRingHom B (schemePointOfRingHom T B f) = f.hom :=
  congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv f)

/-- Coefficient compatibility under the spectrum/global-sections
adjunction is exactly the original relative base-map compatibility. -/
theorem schemePointOfRingHom_base (T : Scheme.{u}) (A B : CommRingCat.{u})
    (f : B ⟶ Γ(T, ⊤)) (c : A ⟶ B) (b : T ⟶ Spec A)
    (scalar : f.hom.comp c.hom = schemeSpecRingHom A b) :
    schemePointOfRingHom T B f ≫ Spec.map c = b := by
  apply schemeSpecRingHom_injective A
  rw [schemeSpecRingHom_spec_comp, schemeSpecRingHom_schemePointOfRingHom]
  exact scalar

/-- Every scheme pullback retains a selected global basis of the actual
named marking, through the canonical finite free-source comparison. -/
theorem hasBasisColumns_pullback {T Y : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (f : Y ⟶ T) :
    hasBasisColumns P generators rank I ((schemeMarkedPullback P generators rank f b).obj A) := by
  intro s
  rw [schemeMarkedPullback_selectedColumns P generators rank f b A I s]
  letI := hI s
  infer_instance

/-- The selected global free-sheaf basis gives actual section coordinates
on every open, via the evaluation of its original invertible marking map. -/
def schemeSelectedSectionEquiv {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.Opens) (s : sig.SortType) :
    (Fin (rank s) → Γ(T, U)) ≃ₗ[Γ(T, U)]
      (A.obj.realization.obj.carrier s).val.obj (.op U) := by
  let q := selectedGeneratorMap generators rank I s ≫ A.obj.marking s
  letI : IsIso q := hI s
  let E := SheafOfModules.evaluation T.ringCatSheaf (.op U)
  exact (SchemeDescent.freeModuleSheafSectionsEquiv T U (rank s)).symm.trans
    (E.mapIso (asIso q)).toLinearEquiv

/-- The actual selected columns give the basis of the original affine
section carrier, rather than a newly chosen unrelated free carrier. -/
def schemeSelectedSectionBasis {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) (s : sig.SortType) :
    Basis (Fin (rank s)) Γ(T, U.1)
      ((schemeMarkedAffineSections P generators rank A U).val.realization.obj.carrier s) :=
  (Pi.basisFun Γ(T, U.1) (Fin (rank s))).map
    (schemeSelectedSectionEquiv P generators rank A I hI U.1 s)

/-- The basis of actual affine sections consists of the originally
selected named marking columns. -/
theorem schemeSelectedSectionBasis_marking {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) (s : sig.SortType) (a : Fin (rank s)) :
    (schemeMarkedAffineSections P generators rank A U).val.marking s (Pi.single (I s a) 1) =
      schemeSelectedSectionBasis P generators rank A I hI U s a := by
  classical
  simp only [schemeMarkedAffineSections_marking_eq, schemeSelectedSectionBasis,
    Basis.map_apply, Pi.basisFun_apply]
  change (A.obj.marking s).val.app (.op U.1)
      ((SchemeDescent.freeModuleSheafSectionsEquiv T U.1 (generators s)).symm (Pi.single (I s a) 1)) =
    (selectedGeneratorMap generators rank I s ≫ A.obj.marking s).val.app (.op U.1)
      ((SchemeDescent.freeModuleSheafSectionsEquiv T U.1 (rank s)).symm (Pi.single a 1))
  have selected :
      (SchemeDescent.freeModuleSheafSectionsEquiv T U.1 (generators s)).symm (Pi.single (I s a) 1) =
      (selectedGeneratorMap generators rank I s).val.app (.op U.1)
        ((SchemeDescent.freeModuleSheafSectionsEquiv T U.1 (rank s)).symm (Pi.single a 1)) := by
    apply (SchemeDescent.freeModuleSheafSectionsEquiv T U.1 (generators s)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (SchemeDescent.freeModuleSheafSectionsEquiv_freeMap T U.1 (fun a => I s a) a).symm
  rw [selected]
  rfl

/-- Each original affine section realization in the selected basis has
normalized coordinates satisfying precisely the original chart Laws. -/
def schemeSelectedSectionChartData {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    NormalizedMarkedFreeRealization (R := Γ(T, U.1)) k I P := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  exact basisNormalizedAffineMarked P generators rank I
    (schemeMarkedAffineSections P generators rank A U)
    (schemeSelectedSectionBasis P generators rank A I hI U)
    (schemeSelectedSectionBasis_marking P generators rank A I hI U)

/-- The normalized chart coordinates retain the actual original affine
section realization through its selected carrier basis. -/
def schemeSelectedSectionChartIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    (schemeSelectedSectionChartData P generators rank A I hI U).val.realization ≅
      (schemeMarkedAffineSections P generators rank A U).val.realization.obj := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  exact basisNormalizedAffineIso P generators rank
    (schemeMarkedAffineSections P generators rank A U)
    (schemeSelectedSectionBasis P generators rank A I hI U)

/-- The normalized affine-section comparison preserves every original
named marking value, including columns outside the selected basis. -/
theorem schemeSelectedSectionChartIso_marking {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) (s : sig.SortType) (x : Fin (generators s) → Γ(T, U.1)) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    (schemeSelectedSectionChartIso P generators rank A I hI U).hom.onSort s
      ((schemeSelectedSectionChartData P generators rank A I hI U).val.marking s x) =
        (schemeMarkedAffineSections P generators rank A U).val.marking s x := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  exact LinearMap.congr_fun (basisNormalizedAffineIso_marking P generators rank
    (schemeMarkedAffineSections P generators rank A U)
    (schemeSelectedSectionBasis P generators rank A I hI U) s) x

/-- The original Law-quotient ring represents each selected-basis affine
section realization of an arbitrary test scheme. -/
def schemeSelectedSectionChartPoint {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    ChartRing rank I P →ₐ[k] Γ(T, U.1) := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  exact chartHomOfRealization k I P (schemeSelectedSectionChartData P generators rank A I hI U)

/-- The quotient-algebra point on each affine open recovers its actual
original marked section realization, on all carriers and named vectors. -/
theorem schemeSelectedSectionChartPoint_comparison {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    ∃ e : (realizationOfChartHom k I P
        (schemeSelectedSectionChartPoint P generators rank A I hI U)).val.realization ≅
          (schemeMarkedAffineSections P generators rank A U).val.realization.obj,
      ∀ s x, e.hom.onSort s ((realizationOfChartHom k I P
        (schemeSelectedSectionChartPoint P generators rank A I hI U)).val.marking s x) =
          (schemeMarkedAffineSections P generators rank A U).val.marking s x := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  have recovered : realizationOfChartHom k I P
      (schemeSelectedSectionChartPoint P generators rank A I hI U) =
        schemeSelectedSectionChartData P generators rank A I hI U :=
    (chartPointEquiv (R := Γ(T, U.1)) k I P).apply_symm_apply
      (schemeSelectedSectionChartData P generators rank A I hI U)
  rw [recovered]
  exact ⟨schemeSelectedSectionChartIso P generators rank A I hI U,
    schemeSelectedSectionChartIso_marking P generators rank A I hI U⟩

/-- The actual section restriction preserves the original base
coefficients, as an algebra map between the corresponding affine rings. -/
def schemeAffineRestrictionAlgHom {T : Scheme.{u}}
    (b : T ⟶ Spec (CommRingCat.of k)) (U V : T.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    letI : Algebra k Γ(T, V.1) := (sectionBaseMap b V.1).toAlgebra
    Γ(T, U.1) →ₐ[k] Γ(T, V.1) := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  letI : Algebra k Γ(T, V.1) := (sectionBaseMap b V.1).toAlgebra
  refine { (T.presheaf.map (homOfLE inside).op).hom with commutes' := ?_ }
  intro r
  exact RingHom.congr_fun (sectionBaseMap_restrict b inside) r

/-- The quotient-chart classifier of the actual selected affine section
realizations commutes with every original affine-open restriction. -/
theorem schemeSelectedSectionChartPoint_restrict {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U V : T.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    letI : Algebra k Γ(T, V.1) := (sectionBaseMap b V.1).toAlgebra
    (schemeAffineRestrictionAlgHom b U V inside).comp
      (schemeSelectedSectionChartPoint P generators rank A I hI U) =
        schemeSelectedSectionChartPoint P generators rank A I hI V := by
  classical
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  letI : Algebra k Γ(T, V.1) := (sectionBaseMap b V.1).toAlgebra
  let r := schemeAffineRestrictionAlgHom b U V inside
  letI : Algebra Γ(T, U.1) Γ(T, V.1) := r.toRingHom.toAlgebra
  let pU := schemeSelectedSectionChartPoint P generators rank A I hI U
  let pV := schemeSelectedSectionChartPoint P generators rank A I hI V
  obtain ⟨eU, mU⟩ := schemeSelectedSectionChartPoint_comparison P generators rank A I hI U
  obtain ⟨eV, mV⟩ := schemeSelectedSectionChartPoint_comparison P generators rank A I hI V
  have changed : normalizedMap k I P r (realizationOfChartHom k I P pU) =
      realizationOfChartHom k I P (r.comp pU) :=
    (chartPointEquiv_natural k I P r pU).symm
  have mapComparison := normalizedMap_tensorComparison k I P r (realizationOfChartHom k I P pU)
  rw [changed] at mapComparison
  obtain ⟨eMap, mMap⟩ := mapComparison
  let eRes := schemeMarkedAffineSectionsRestrictionIso P generators rank A U V inside
  let e := eMap.symm ≪≫
    (TensorRealization.extendStructureFunctor Γ(T, U.1) Γ(T, V.1) sig).mapIso eU ≪≫
      eRes ≪≫ eV.symm
  change r.comp pU = pV
  apply chartHom_eq_of_marked_iso P generators rank I _ _ e
  have equalMarking (s : sig.SortType) :
      (e.hom.onSort s).comp ((realizationOfChartHom k I P (r.comp pU)).val.marking s) =
        (realizationOfChartHom k I P pV).val.marking s := by
    apply (Pi.basisFun Γ(T, V.1) (Fin (generators s))).ext
    intro a
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    let xU := (Pi.single a (1 : Γ(T, U.1)) : Fin (generators s) → Γ(T, U.1))
    let xV := (Pi.single a (1 : Γ(T, V.1)) : Fin (generators s) → Γ(T, V.1))
    have mapVector : (fun j => r (xU j)) = xV := by
      funext j
      simp [xU, xV, Pi.single_apply]
    have forward := mMap s xU
    rw [mapVector] at forward
    have inverse : eMap.inv.onSort s ((realizationOfChartHom k I P (r.comp pU)).val.marking s xV) =
        (1 : Γ(T, V.1)) ⊗ₜ[Γ(T, U.1)] ((realizationOfChartHom k I P pU).val.marking s xU) := by
      rw [← forward]
      exact (tensorStructureIsoOnSort eMap s).symm_apply_apply _
    change eV.inv.onSort s (eRes.hom.onSort s
      ((eU.hom.onSort s).baseChange Γ(T, V.1)
        (eMap.inv.onSort s ((realizationOfChartHom k I P (r.comp pU)).val.marking s xV)))) =
      (realizationOfChartHom k I P pV).val.marking s xV
    rw [inverse, LinearMap.baseChange_tmul, mU]
    have restrictColumn : eRes.hom.onSort s
        ((1 : Γ(T, V.1)) ⊗ₜ[Γ(T, U.1)]
          ((schemeMarkedAffineSections P generators rank A U).val.marking s xU)) =
      (schemeMarkedAffineSections P generators rank A V).val.marking s xV :=
      schemeMarkedAffineSectionsRestrictionIso_column P generators rank A U V inside s a
    rw [restrictColumn, ← mV s xV]
    exact (tensorStructureIsoOnSort eV s).symm_apply_apply _
  intro s x
  exact LinearMap.congr_fun (equalMarking s) x

/-- The actual affine section chart points, regarded as morphisms of
coefficient rings before gluing them over the affine basis. -/
def schemeSelectedAffineRingFamily {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) : CommRingCat.of (ChartRing rank I P) ⟶ Γ(T, U.1) := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  exact CommRingCat.ofHom (schemeSelectedSectionChartPoint P generators rank A I hI U).toRingHom

/-- The original affine chart coefficient maps form a compatible family
on the actual affine basis of the arbitrary test scheme. -/
theorem schemeSelectedAffineRingFamily_compatible {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U V : T.affineOpens) (inside : V.1 ≤ U.1) :
    schemeSelectedAffineRingFamily P generators rank A I hI U ≫
      T.presheaf.map (homOfLE inside).op =
        schemeSelectedAffineRingFamily P generators rank A I hI V := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  letI : Algebra k Γ(T, V.1) := (sectionBaseMap b V.1).toAlgebra
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom
    (schemeSelectedSectionChartPoint_restrict P generators rank A I hI U V inside)

/-- The actual selected affine coordinates glue to a coefficient map on
all global sections of the arbitrary test scheme. -/
def schemeSelectedChartRingHom {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A) :
    CommRingCat.of (ChartRing rank I P) ⟶ Γ(T, ⊤) :=
  affineBasisRingHom T (CommRingCat.of (ChartRing rank I P))
    (schemeSelectedAffineRingFamily P generators rank A I hI)
    (schemeSelectedAffineRingFamily_compatible P generators rank A I hI)

/-- The glued coefficient map recovers each of its actual affine chart
points under the unchanged structure-sheaf restriction. -/
theorem schemeSelectedChartRingHom_restrict {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : T.affineOpens) :
    schemeSelectedChartRingHom P generators rank A I hI ≫
      T.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op =
        schemeSelectedAffineRingFamily P generators rank A I hI U :=
  affineBasisRingHom_restrict T _ _ _ U

/-- The actual selected coordinates of a marked realization classify it
by a genuine morphism into the original affine Law-quotient chart. -/
def schemeSelectedChartHom {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A) :
    T ⟶ chartScheme P generators rank I :=
  schemePointOfRingHom T (CommRingCat.of (ChartRing rank I P))
    (schemeSelectedChartRingHom P generators rank A I hI)

/-- The classifier constructed on all test schemes lies over the
original coefficient spectrum, with its original base map. -/
theorem schemeSelectedChartHom_base {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A) :
    schemeSelectedChartHom P generators rank A I hI ≫ chartBase P generators rank I = b := by
  apply schemePointOfRingHom_base T (CommRingCat.of k)
    (CommRingCat.of (ChartRing rank I P))
  apply affineBasisRingHom_scalar T (CommRingCat.of (ChartRing rank I P))
    (algebraMap k (ChartRing rank I P)) b
  intro U r
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  exact (schemeSelectedSectionChartPoint P generators rank A I hI U).commutes r

/-- The selected-basis chart classifier is an actual point in the
category of schemes over the original coefficient spectrum. -/
def schemeSelectedChartOverPoint {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A) :
    Over.mk b ⟶ Over.mk (chartBase P generators rank I) :=
  Over.homMk (schemeSelectedChartHom P generators rank A I hI)
    (schemeSelectedChartHom_base P generators rank A I hI)

/-- Forget only the original marking data, retaining the actual
realization and its structure-preserving morphisms. -/
def schemeMarkedToRealizationFunctor {T : Scheme.{u}} (b : T ⟶ Spec (CommRingCat.of k)) :
    SchemeMarkedRealization P generators rank b ⥤ SchemeRealization P rank b where
  obj A := A.obj.realization
  map f := f.hom.realization
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An actual marked isomorphism induces the actual structure isomorphism
of its affine section realizations, through the section functor. -/
def schemeMarkedSectionsIso {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}
    {A B : SchemeMarkedRealization P generators rank b} (e : A ≅ B) (U : T.affineOpens) :
    (schemeMarkedAffineSections P generators rank A U).val.realization.obj ≅
      (schemeMarkedAffineSections P generators rank B U).val.realization.obj :=
  (sectionsStructureFunctor U.1).mapIso
    ((schemeRealizationProperty P rank b).ι.mapIso
      ((schemeMarkedToRealizationFunctor P generators rank b).mapIso e))

/-- The affine section isomorphism of marked objects preserves the actual
coefficient marking on every original named vector. -/
theorem schemeMarkedSectionsIso_marking {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (e : A ≅ B) (U : T.affineOpens) (s : sig.SortType) (x : Fin (generators s) → Γ(T, U.1)) :
    (schemeMarkedSectionsIso P generators rank e U).hom.onSort s
      ((schemeMarkedAffineSections P generators rank A U).val.marking s x) =
        (schemeMarkedAffineSections P generators rank B U).val.marking s x := by
  exact congrArg (fun q => q.val.app (.op U.1)
    ((SchemeDescent.freeModuleSheafSectionsEquiv T U.1 (generators s)).symm x))
      (e.hom.hom.preserves s)

/-- Isomorphic actual marked objects with the same selected basis chart
have identical original affine quotient-ring classifiers. -/
theorem schemeSelectedSectionChartPoint_eq_of_iso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (e : A ≅ B) (U : T.affineOpens) :
    letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
    schemeSelectedSectionChartPoint P generators rank A I hA U =
      schemeSelectedSectionChartPoint P generators rank B I hB U := by
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  obtain ⟨eA, mA⟩ := schemeSelectedSectionChartPoint_comparison P generators rank A I hA U
  obtain ⟨eB, mB⟩ := schemeSelectedSectionChartPoint_comparison P generators rank B I hB U
  let eS := schemeMarkedSectionsIso P generators rank e U
  let comparison := eA ≪≫ eS ≪≫ eB.symm
  apply chartHom_eq_of_marked_iso P generators rank I _ _ comparison
  intro s x
  change eB.inv.onSort s (eS.hom.onSort s (eA.hom.onSort s _)) = _
  rw [mA, schemeMarkedSectionsIso_marking, ← mB s x]
  exact (tensorStructureIsoOnSort eB s).symm_apply_apply _

/-- The global coefficient classifier of a selected-basis marked object
is invariant under its original marking-preserving isomorphisms. -/
theorem schemeSelectedChartRingHom_eq_of_iso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (e : A ≅ B) :
    schemeSelectedChartRingHom P generators rank A I hA =
      schemeSelectedChartRingHom P generators rank B I hB := by
  apply globalRingHom_eq_of_affine_restrict T (CommRingCat.of (ChartRing rank I P))
  intro U
  rw [schemeSelectedChartRingHom_restrict, schemeSelectedChartRingHom_restrict]
  apply CommRingCat.hom_ext
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap b U.1).toAlgebra
  exact congrArg AlgHom.toRingHom
    (schemeSelectedSectionChartPoint_eq_of_iso P generators rank I hA hB e U)

/-- The actual scheme-valued classifier is invariant under original
marked isomorphisms, on every test scheme. -/
theorem schemeSelectedChartHom_eq_of_iso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (e : A ≅ B) :
    schemeSelectedChartHom P generators rank A I hA =
      schemeSelectedChartHom P generators rank B I hB :=
  congrArg (schemePointOfRingHom T (CommRingCat.of (ChartRing rank I P)))
    (schemeSelectedChartRingHom_eq_of_iso P generators rank I hA hB e)

/-- The actual relative chart point is invariant under the original
isomorphisms in the selected-basis marked groupoid. -/
theorem schemeSelectedChartOverPoint_eq_of_iso {T : Scheme.{u}}
    {b : T ⟶ Spec (CommRingCat.of k)} {A B : SchemeMarkedRealization P generators rank b}
    (I : ChartIndex (sig := sig) generators rank)
    (hA : hasBasisColumns P generators rank I A) (hB : hasBasisColumns P generators rank I B)
    (e : A ≅ B) :
    schemeSelectedChartOverPoint P generators rank A I hA =
      schemeSelectedChartOverPoint P generators rank B I hB := by
  apply Over.OverMorphism.ext
  exact schemeSelectedChartHom_eq_of_iso P generators rank I hA hB e

/-- An isomorphism-invariant object classifier defines a functor from
the actual core into its discrete target. This abstract form keeps large
geometric classifiers out of the category-law type checking. -/
private def coreDiscreteClassifier {C : Type*} [Category* C] {X : Type*}
    (q : C → X) (invariant : ∀ {A B : C}, (A ≅ B) → q A = q B) :
    Core C ⥤ Discrete X where
  obj A := Discrete.mk (q A.of)
  map f := Discrete.eqToHom (invariant f.iso)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Forward classification on the actual selected-basis marked groupoid,
with every original isomorphism sent to equality of relative scheme points. -/
def chartClassifierFunctor (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    Core ((hasBasisColumns P generators rank I (b := b)).FullSubcategory) ⥤
      Discrete (Over.mk b ⟶ Over.mk (chartBase P generators rank I)) :=
  coreDiscreteClassifier
    (fun A => schemeSelectedChartOverPoint P generators rank A.obj I A.property)
    (fun e => schemeSelectedChartOverPoint_eq_of_iso P generators rank I _ _
      ((hasBasisColumns P generators rank I (b := b)).ι.mapIso e))

/-- Rigidity of surjective actual markings makes the forward chart
classifier faithful on the original marked groupoid. -/
instance chartClassifierFunctor_faithful (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    (chartClassifierFunctor P generators rank I T b).Faithful where
  map_injective {A B} f g _ := by
    apply Core.hom_ext
    apply ObjectProperty.hom_ext
    exact (schemeMarked_hom_subsingleton P generators rank A.of.obj B.of.obj).elim _ _

end
end SHIGURE.RealizationFamilies.Marked
