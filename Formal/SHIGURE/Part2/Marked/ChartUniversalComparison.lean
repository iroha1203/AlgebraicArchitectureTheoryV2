import Formal.SHIGURE.Part2.Marked.AllSchemeChartComparison
import Formal.SHIGURE.Part2.Marked.AffineMarkedSchemeComparison
import Formal.SHIGURE.Part2.Marked.MarkedPullbackCoherence

/-! # The original universal marked chart and its arbitrary pullbacks

Construction 6.4 uses the normalized identity point of the original chart
ring. Its selected original columns remain bases on every test scheme.
The actual affine-section classifier recovers each original chart point.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped TensorProduct ChangeOfRings
noncomputable section
variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- An actual affine marking whose selected original columns are a basis
has that same basis after passage to its actual module sheaf. -/
theorem hasBasisColumns_affineMarkedToScheme {R : Type u} [CommRing R] {c : k →+* R}
    (A : AffineMarkedRealization P generators rank c)
    (I : ChartIndex (sig := sig) generators rank)
    (basis : ∀ s, Basis (Fin (rank s)) R (A.val.realization.obj.carrier s))
    (columns : ∀ s a, A.val.marking s (Pi.single (I s a) 1) = basis s a) :
    hasBasisColumns P generators rank I (affineMarkedToScheme P generators rank A) := by
  classical
  intro s
  let T := tilde.functor (CommRingCat.of R)
  let selection : (Fin (rank s) → R) →ₗ[R] (Fin (generators s) → R) :=
    Fintype.linearCombination R (fun a => Pi.single (I s a) 1)
  have coefficient : (A.val.marking s).comp selection = (basis s).equivFun.symm.toLinearMap := by
    apply (Pi.basisFun R (Fin (rank s))).ext
    intro a
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change A.val.marking s (selection (Pi.single a 1)) =
      (basis s).equivFun.symm (Pi.single a 1)
    rw [Fintype.linearCombination_apply_single]
    simpa only [Basis.equivFun_symm_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] using columns s a
  have selected : selectedGeneratorMap generators rank I s ≫
      (affineMarkedToScheme P generators rank A).obj.marking s =
      (freeModuleSheafAffineIso (CommRingCat.of R) (rank s)).hom ≫
        T.map (ModuleCat.ofHom (basis s).equivFun.symm.toLinearMap) := by
    change selectedGeneratorMap generators rank I s ≫
      ((freeModuleSheafAffineIso (CommRingCat.of R) (generators s)).hom ≫
        T.map (ModuleCat.ofHom (A.val.marking s))) = _
    rw [← Category.assoc]
    unfold selectedGeneratorMap
    rw [freeModuleSheafAffineIso_freeMap, Category.assoc]
    change _ ≫ (T.map _ ≫ T.map _) = _
    rw [← T.map_comp]
    congr 1
    apply congrArg T.map
    apply ModuleCat.hom_ext
    exact coefficient
  rw [selected]
  letI : IsIso (ModuleCat.ofHom (basis s).equivFun.symm.toLinearMap) :=
    ((basis s).equivFun.symm.toModuleIso).isIso_hom
  infer_instance

/-- The normalized universal ring point gives the actual universal marked
sheaf realization on each original affine quotient chart. -/
def chartUniversalMarked (I : ChartIndex (sig := sig) generators rank) :
    SchemeMarkedRealization P generators rank (chartBase P generators rank I) := by
  let D := realizationOfChartHom k I P (AlgHom.id k (ChartRing rank I P))
  exact affineMarkedToScheme P generators rank
    ⟨⟨normalizedToAffine P D, D.val.marking⟩, FreeMarkedData.IsNormalized.surjective D.val D.property.1⟩

/-- In Construction 6.4 the selected original universal columns are a
basis of the actual carrier sheaves, by normalization of the identity point. -/
theorem hasBasisColumns_chartUniversalMarked (I : ChartIndex (sig := sig) generators rank) :
    hasBasisColumns P generators rank I (chartUniversalMarked P generators rank I) := by
  let D := realizationOfChartHom k I P (AlgHom.id k (ChartRing rank I P))
  exact hasBasisColumns_affineMarkedToScheme P generators rank _ I D.val.carrierBasis D.property.1

/-- Pulling the actual universal chart object along any test-scheme point
retains the indicated original named columns as a global basis. -/
theorem hasBasisColumns_chartUniversalMarked_pullback
    (I : ChartIndex (sig := sig) generators rank) {T : Scheme.{u}}
    (f : T ⟶ chartScheme P generators rank I) :
    hasBasisColumns P generators rank I
      ((schemeMarkedPullback P generators rank f (chartBase P generators rank I)).obj
        (chartUniversalMarked P generators rank I)) :=
  hasBasisColumns_pullback P generators rank _ I
    (hasBasisColumns_chartUniversalMarked P generators rank I) f

/-- On the original affine free source, the same named vector is the
canonical section of its original coefficient basis vector. -/
private theorem freeAffineSource_basis (R : CommRingCat.{u}) (m : ℕ) (a : Fin m) :
    (freeModuleSheafAffineIso R m).hom.val.app (.op ⊤)
      ((SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤ m).symm (Pi.single a 1)) =
      StructureSheaf.toOpenₗ R (ModuleCat.of R (Fin m → R)) ⊤ (Pi.single a 1) := by
  let g : ModuleCat.of R R ⟶ ModuleCat.of R (Fin m → R) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton R (Fin m → R) (Pi.single a 1))
  have source : (SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤ m).symm
      (Pi.single a 1) =
      (SheafOfModules.ιFree (R := (Spec R).ringCatSheaf)
        (⟨a⟩ : ULift.{u} (Fin m))).val.app (.op ⊤) ((Scheme.ΓSpecIso R).inv (1 : R)) := by
    apply (SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤ m).injective
    rw [LinearEquiv.apply_symm_apply,
      SchemeDescent.freeModuleSheafSectionsEquiv_ιFree, map_one]
  rw [source]
  have marked := congrArg (fun q => q.val.app (.op ⊤) ((Scheme.ΓSpecIso R).inv (1 : R)))
    (freeModuleSheafAffineIso_ιFree R m a)
  dsimp only at marked
  rw [moduleSheaf_comp_apply] at marked
  refine marked.trans ?_
  have natural := congrArg (fun q => q (1 : R)) (tilde.toOpen_map_app g ⊤)
  change (tilde.map g).val.app (.op ⊤) ((Scheme.ΓSpecIso R).inv (1 : R)) =
    StructureSheaf.toOpenₗ R (ModuleCat.of R (Fin m → R)) ⊤ (g 1) at natural
  have coeff : g 1 = Pi.single a 1 := by
    change (1 : R) • (Pi.single a 1 : Fin m → R) = Pi.single a 1
    rw [one_smul]
  rw [coeff] at natural
  exact natural

/-- The affine associated-sheaf section comparison preserves every
original marking basis vector, including its canonical coefficient image. -/
private theorem affineMarkedToScheme_top_marking {R : CommRingCat.{u}} {c : k →+* R}
    (A : AffineMarkedRealization P generators rank c) (s : sig.SortType)
    (a : Fin (generators s)) :
    (affineOpenSectionsStructureIso A.val.realization.obj
      (⟨⊤, isAffineOpen_top _⟩ : (Spec R).affineOpens)).hom.onSort s
        ((1 : Γ(Spec R, ⊤)) ⊗ₜ[R]
          (A.val.marking s (Pi.single a 1))) =
      (schemeMarkedAffineSections P generators rank (affineMarkedToScheme P generators rank A)
        ⟨⊤, isAffineOpen_top _⟩).val.marking s (Pi.single a 1) := by
  change (affineOpenTensorSectionsIso ⟨⊤, isAffineOpen_top _⟩
    (A.val.realization.obj.carrier s)).hom _ = _
  rw [affineOpenTensorSectionsIso_unit]
  change _ = (tilde.map (ModuleCat.ofHom (A.val.marking s))).val.app (.op ⊤)
    ((freeModuleSheafAffineIso R (generators s)).hom.val.app (.op ⊤)
      ((SchemeDescent.freeModuleSheafSectionsEquiv (Spec R) ⊤
        (generators s)).symm (Pi.single a 1)))
  rw [freeAffineSource_basis, tilde_map_toOpen]
  rfl

/-- The actual map of affine-open section rings preserves the original
base coefficients under arbitrary geometric pullback. -/
def schemePullbackSectionAlgHom {X Y : Scheme.{u}}
    (f : Y ⟶ X) (b : X ⟶ Spec (CommRingCat.of k))
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra k Γ(X, U.1) := (sectionBaseMap b U.1).toAlgebra
    letI : Algebra k Γ(Y, V.1) := (sectionBaseMap (f ≫ b) V.1).toAlgebra
    Γ(X, U.1) →ₐ[k] Γ(Y, V.1) := by
  letI : Algebra k Γ(X, U.1) := (sectionBaseMap b U.1).toAlgebra
  letI : Algebra k Γ(Y, V.1) := (sectionBaseMap (f ≫ b) V.1).toAlgebra
  refine { (f.appLE U.1 V.1 inside).hom with commutes' := ?_ }
  intro r
  exact RingHom.congr_fun (sectionBaseMap_appLE f b inside) r

/-- The selected-basis affine classifier commutes with arbitrary
geometric pullback, through actual pullback of its original marked sections. -/
theorem schemeSelectedSectionChartPoint_pullback {X Y : Scheme.{u}}
    {b : X ⟶ Spec (CommRingCat.of k)} (f : Y ⟶ X)
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A)
    (U : X.affineOpens) (V : Y.affineOpens) (inside : V.1 ≤ f ⁻¹ᵁ U.1) :
    letI : Algebra k Γ(X, U.1) := (sectionBaseMap b U.1).toAlgebra
    letI : Algebra k Γ(Y, V.1) := (sectionBaseMap (f ≫ b) V.1).toAlgebra
    (schemePullbackSectionAlgHom f b U V inside).comp
      (schemeSelectedSectionChartPoint P generators rank A I hI U) =
        schemeSelectedSectionChartPoint P generators rank
          ((schemeMarkedPullback P generators rank f b).obj A) I
          (hasBasisColumns_pullback P generators rank A I hI f) V := by
  classical
  letI : Algebra k Γ(X, U.1) := (sectionBaseMap b U.1).toAlgebra
  letI : Algebra k Γ(Y, V.1) := (sectionBaseMap (f ≫ b) V.1).toAlgebra
  let r := schemePullbackSectionAlgHom f b U V inside
  letI : Algebra Γ(X, U.1) Γ(Y, V.1) := r.toRingHom.toAlgebra
  let pU := schemeSelectedSectionChartPoint P generators rank A I hI U
  let B := (schemeMarkedPullback P generators rank f b).obj A
  let hB := hasBasisColumns_pullback P generators rank A I hI f
  let pV := schemeSelectedSectionChartPoint P generators rank B I hB V
  obtain ⟨eU, mU⟩ := schemeSelectedSectionChartPoint_comparison P generators rank A I hI U
  obtain ⟨eV, mV⟩ := schemeSelectedSectionChartPoint_comparison P generators rank B I hB V
  have changed : normalizedMap k I P r (realizationOfChartHom k I P pU) =
      realizationOfChartHom k I P (r.comp pU) :=
    (chartPointEquiv_natural k I P r pU).symm
  have mapComparison := normalizedMap_tensorComparison k I P r (realizationOfChartHom k I P pU)
  rw [changed] at mapComparison
  obtain ⟨eMap, mMap⟩ := mapComparison
  let eRes := schemeMarkedPullbackSectionsIso P generators rank f A U V inside
  let e := eMap.symm ≪≫
    (TensorRealization.extendStructureFunctor Γ(X, U.1) Γ(Y, V.1) sig).mapIso eU ≪≫
      eRes ≪≫ eV.symm
  change r.comp pU = pV
  apply chartHom_eq_of_marked_iso P generators rank I _ _ e
  have equalMarking (s : sig.SortType) :
      (e.hom.onSort s).comp ((realizationOfChartHom k I P (r.comp pU)).val.marking s) =
        (realizationOfChartHom k I P pV).val.marking s := by
    apply (Pi.basisFun Γ(Y, V.1) (Fin (generators s))).ext
    intro a
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    let xU := (Pi.single a (1 : Γ(X, U.1)) : Fin (generators s) → Γ(X, U.1))
    let xV := (Pi.single a (1 : Γ(Y, V.1)) : Fin (generators s) → Γ(Y, V.1))
    have mapVector : (fun j => r (xU j)) = xV := by
      funext j
      simp [xU, xV, Pi.single_apply]
    have forward := mMap s xU
    rw [mapVector] at forward
    have inverse : eMap.inv.onSort s ((realizationOfChartHom k I P (r.comp pU)).val.marking s xV) =
        (1 : Γ(Y, V.1)) ⊗ₜ[Γ(X, U.1)] ((realizationOfChartHom k I P pU).val.marking s xU) := by
      rw [← forward]
      exact (tensorStructureIsoOnSort eMap s).symm_apply_apply _
    change eV.inv.onSort s (eRes.hom.onSort s
      ((eU.hom.onSort s).baseChange Γ(Y, V.1)
        (eMap.inv.onSort s ((realizationOfChartHom k I P (r.comp pU)).val.marking s xV)))) =
      (realizationOfChartHom k I P pV).val.marking s xV
    rw [inverse, LinearMap.baseChange_tmul, mU]
    have restrictColumn : eRes.hom.onSort s
        ((1 : Γ(Y, V.1)) ⊗ₜ[Γ(X, U.1)]
          ((schemeMarkedAffineSections P generators rank A U).val.marking s xU)) =
      (schemeMarkedAffineSections P generators rank B V).val.marking s xV :=
      by
        have h := schemeMarkedPullbackSectionsIso_marking_unit P generators rank f A U V inside s xU
        change eRes.hom.onSort s _ = (schemeMarkedAffineSections P generators rank B V).val.marking s
          (fun j => r (xU j)) at h
        rw [mapVector] at h
        exact h
    rw [restrictColumn, ← mV s xV]
    exact (tensorStructureIsoOnSort eV s).symm_apply_apply _
  intro s x
  exact LinearMap.congr_fun (equalMarking s) x

/-- The original quotient ring acts on the top-open sections of its
spectrum by the canonical spectrum comparison and the original base algebra. -/
def chartTopCoefficientAlgHom (I : ChartIndex (sig := sig) generators rank) :
    letI : Algebra k Γ(chartScheme P generators rank I, ⊤) :=
      (sectionBaseMap (chartBase P generators rank I) ⊤).toAlgebra
    ChartRing rank I P →ₐ[k] Γ(chartScheme P generators rank I, ⊤) := by
  letI : Algebra k Γ(chartScheme P generators rank I, ⊤) :=
    (sectionBaseMap (chartBase P generators rank I) ⊤).toAlgebra
  refine { (Scheme.ΓSpecIso (CommRingCat.of (ChartRing rank I P))).inv.hom with
    commutes' := ?_ }
  intro r
  change _ = sectionBaseMap
    (Spec.map (CommRingCat.ofHom (algebraMap k (ChartRing rank I P)))) ⊤ r
  rw [sectionBaseMap_affine, affineOpenCoefficientMap_top]
  rfl

/-- Transport a normalized coefficient-extension comparison to an
already fixed scalar action before specializing any concrete chart objects. -/
private theorem normalizedMap_tensorComparison_of_algebraMap
    {R S : Type u} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
    (I : ChartIndex (sig := sig) generators rank) (f : R →ₐ[k] S)
    (scalar : f.toRingHom = algebraMap R S)
    (D : NormalizedMarkedFreeRealization (R := R) k I P) :
    ∃ e : TensorRealization.extendStructure R S D.val.realization ≅
        (normalizedMap k I P f D).val.realization,
      ∀ (s : sig.SortType) (x : Fin (generators s) → R),
        e.hom.onSort s ((1 : S) ⊗ₜ[R] D.val.marking s x) =
          (normalizedMap k I P f D).val.marking s (fun j => f (x j)) := by
  have algebraEq : f.toRingHom.toAlgebra = (inferInstance : Algebra R S) := by
    rw [scalar, toAlgebra_algebraMap]
  have comparison := normalizedMap_tensorComparison k I P f D
  rw [algebraEq] at comparison
  exact comparison

/-- At the whole original chart the actual selected affine-section
classifier is precisely its canonical spectrum coefficient map. -/
theorem schemeSelectedSectionChartPoint_chartUniversalMarked_top
    (I : ChartIndex (sig := sig) generators rank) :
    letI : Algebra k Γ(chartScheme P generators rank I, ⊤) :=
      (sectionBaseMap (chartBase P generators rank I) ⊤).toAlgebra
    schemeSelectedSectionChartPoint P generators rank (chartUniversalMarked P generators rank I)
      I (hasBasisColumns_chartUniversalMarked P generators rank I) ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (ChartRing rank I P)))⟩ =
        chartTopCoefficientAlgHom P generators rank I := by
  classical
  let R := CommRingCat.of (ChartRing rank I P)
  let U : (Spec R).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let S := Γ(Spec R, U.1)
  letI : Algebra R S :=
    IsAffineOpen.instAlgebraCarrierObjOppositeOpensCarrierCarrierCommRingCatSpecPresheafOpOpens
  letI : Algebra k S := (sectionBaseMap (chartBase P generators rank I) U.1).toAlgebra
  let p : R →ₐ[k] S := chartTopCoefficientAlgHom P generators rank I
  let D := realizationOfChartHom k I P (AlgHom.id k (ChartRing rank I P))
  let A : AffineMarkedRealization P generators rank (algebraMap k R) :=
    ⟨⟨normalizedToAffine P D, D.val.marking⟩, FreeMarkedData.IsNormalized.surjective D.val D.property.1⟩
  let C : SchemeMarkedRealization P generators rank
      (Spec.map (CommRingCat.ofHom (algebraMap k R))) := chartUniversalMarked P generators rank I
  let hC : hasBasisColumns P generators rank I C :=
    hasBasisColumns_chartUniversalMarked P generators rank I
  have scalar : p.toRingHom = algebraMap R S := by
    change p.toRingHom = algebraMap R Γ(Spec R, ⊤)
    rw [← affineOpenCoefficientMap_eq_algebraMap (R := R) ⊤,
      affineOpenCoefficientMap_top]
    rfl
  have mapComparison := normalizedMap_tensorComparison_of_algebraMap P generators rank I p scalar D
  have changed : normalizedMap k I P p D = realizationOfChartHom k I P p := by
    simpa only [AlgHom.comp_id] using
      (chartPointEquiv_natural k I P p (AlgHom.id k (ChartRing rank I P))).symm
  rw [changed] at mapComparison
  obtain ⟨eMap, mMap⟩ := mapComparison
  let eSections := affineOpenSectionsStructureIso D.val.realization U
  obtain ⟨eC, mC⟩ := schemeSelectedSectionChartPoint_comparison P generators rank C I hC U
  let e := eMap.symm ≪≫ eSections ≪≫ eC.symm
  symm
  apply chartHom_eq_of_marked_iso P generators rank I _ _ e
  have equalMarking (s : sig.SortType) :
      (e.hom.onSort s).comp ((realizationOfChartHom k I P p).val.marking s) =
        (realizationOfChartHom k I P
          (schemeSelectedSectionChartPoint P generators rank C I hC U)).val.marking s := by
    apply (Pi.basisFun S (Fin (generators s))).ext
    intro a
    simp only [LinearMap.comp_apply, Pi.basisFun_apply]
    let xR := (Pi.single a (1 : R) : Fin (generators s) → R)
    let xS := (Pi.single a (1 : S) : Fin (generators s) → S)
    have mapVector : (fun j => p (xR j)) = xS := by
      funext j
      simp [xR, xS, Pi.single_apply]
    have forward := mMap s xR
    rw [mapVector] at forward
    have inverse : eMap.inv.onSort s ((realizationOfChartHom k I P p).val.marking s xS) =
        (1 : S) ⊗ₜ[R] D.val.marking s xR := by
      rw [← forward]
      exact (tensorStructureIsoOnSort eMap s).symm_apply_apply _
    change eC.inv.onSort s (eSections.hom.onSort s
      (eMap.inv.onSort s ((realizationOfChartHom k I P p).val.marking s xS))) = _
    rw [inverse]
    have sectionColumn : eSections.hom.onSort s ((1 : S) ⊗ₜ[R] D.val.marking s xR) =
        (schemeMarkedAffineSections P generators rank C U).val.marking s xS :=
      affineMarkedToScheme_top_marking P generators rank A s a
    rw [sectionColumn, ← mC s xS]
    exact (tensorStructureIsoOnSort eC s).symm_apply_apply _
  intro s x
  exact LinearMap.congr_fun (equalMarking s) x

/-- Pulling the original universal chart to any scheme point and reading
its actual selected affine-section classifier recovers that same point. -/
theorem schemeSelectedChartHom_chartUniversalMarked_pullback
    (I : ChartIndex (sig := sig) generators rank) {T : Scheme.{u}}
    (f : T ⟶ chartScheme P generators rank I) :
    schemeSelectedChartHom P generators rank
      ((schemeMarkedPullback P generators rank f (chartBase P generators rank I)).obj
        (chartUniversalMarked P generators rank I)) I
      (hasBasisColumns_chartUniversalMarked_pullback P generators rank I f) = f := by
  let C := chartUniversalMarked P generators rank I
  let hC := hasBasisColumns_chartUniversalMarked P generators rank I
  let A := (schemeMarkedPullback P generators rank f (chartBase P generators rank I)).obj C
  let hA := hasBasisColumns_chartUniversalMarked_pullback P generators rank I f
  apply schemeSpecRingHom_injective (CommRingCat.of (ChartRing rank I P))
  change schemeSpecRingHom _ (schemePointOfRingHom T _
    (schemeSelectedChartRingHom P generators rank A I hA)) = _
  rw [schemeSpecRingHom_schemePointOfRingHom]
  apply congrArg CommRingCat.Hom.hom
  change schemeSelectedChartRingHom P generators rank A I hA =
    CommRingCat.ofHom (schemeSpecRingHom (CommRingCat.of (ChartRing rank I P)) f)
  apply globalRingHom_eq_of_affine_restrict T (CommRingCat.of (ChartRing rank I P))
  intro U
  rw [schemeSelectedChartRingHom_restrict]
  let V : (chartScheme P generators rank I).affineOpens :=
    ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of (ChartRing rank I P)))⟩
  have inside : U.1 ≤ f ⁻¹ᵁ V.1 := by simp [V]
  letI : Algebra k Γ(T, U.1) := (sectionBaseMap (f ≫ chartBase P generators rank I) U.1).toAlgebra
  letI : Algebra k Γ(chartScheme P generators rank I, ⊤) :=
    (sectionBaseMap (chartBase P generators rank I) ⊤).toAlgebra
  have natural := schemeSelectedSectionChartPoint_pullback P generators rank f C I hC V U inside
  rw [schemeSelectedSectionChartPoint_chartUniversalMarked_top] at natural
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have readout := AlgHom.congr_fun natural r
  exact readout.symm

/-- Rewriting the fixed base-map equation preserves the actual selected
coefficient classifier; only its proof of the original Laws is transported. -/
theorem schemeSelectedChartHom_baseCongr {T : Scheme.{u}}
    {b c : T ⟶ Spec (CommRingCat.of k)} (h : b = c)
    (A : SchemeMarkedRealization P generators rank b)
    (I : ChartIndex (sig := sig) generators rank) (hI : hasBasisColumns P generators rank I A) :
    schemeSelectedChartHom P generators rank
      ((schemeMarkedBaseCongrFunctor P generators rank h).obj A) I hI =
        schemeSelectedChartHom P generators rank A I hI := by
  cases h
  rcases A with ⟨⟨⟨F, hF⟩, marking⟩, hMarking⟩
  rfl

/-- A relative chart point supplies the original pullback of the actual
universal marked chart, with its selected global basis in the fixed fiber. -/
def chartPointObject (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k))
    (f : Over.mk b ⟶ Over.mk (chartBase P generators rank I)) :
    ((hasBasisColumns P generators rank I (b := b)).FullSubcategory) :=
  ⟨(schemeMarkedBaseCongrFunctor P generators rank f.w).obj
    ((schemeMarkedPullback P generators rank f.left (chartBase P generators rank I)).obj
      (chartUniversalMarked P generators rank I)),
    hasBasisColumns_chartUniversalMarked_pullback P generators rank I f.left⟩

/-- The forward selected-basis classifier recovers every original
relative chart point from the original universal marked pullback. -/
theorem chartClassifierFunctor_chartPointObject
    (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k))
    (f : Over.mk b ⟶ Over.mk (chartBase P generators rank I)) :
    (chartClassifierFunctor P generators rank I T b).obj
      ⟨chartPointObject P generators rank I T b f⟩ = Discrete.mk f := by
  apply congrArg Discrete.mk
  apply Over.OverMorphism.ext
  have h := schemeSelectedChartHom_chartUniversalMarked_pullback P generators rank I f.left
  change schemeSelectedChartHom P generators rank
    ((schemeMarkedBaseCongrFunctor P generators rank f.w).obj _) I _ = f.left
  rw [schemeSelectedChartHom_baseCongr]
  exact h

/-- Construction 6.4: every actual relative chart point lies in the
essential image of the original selected-basis marked classifier. -/
instance chartClassifierFunctor_essSurj (I : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k)) :
    (chartClassifierFunctor P generators rank I T b).EssSurj where
  mem_essImage f := ⟨⟨chartPointObject P generators rank I T b f.as⟩,
    ⟨eqToIso (chartClassifierFunctor_chartPointObject P generators rank I T b f.as)⟩⟩

end
end SHIGURE.RealizationFamilies.Marked
