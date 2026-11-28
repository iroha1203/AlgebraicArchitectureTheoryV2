import Formal.SHIGURE.Part2.Marked.ChartAmbientSpecialization
import Formal.SHIGURE.Part2.Marked.MarkedRealizations
import Mathlib.AlgebraicGeometry.Gluing

/-! # Gluing the actual affine marked quotient charts

Construction 6.4 glues the original residual quotient charts along the actual
determinant opens. Coordinate-ring maps descend from the ambient localized
coefficient formulas, retaining all original generating labels and Laws.

## Implementation notes

The determinant-open affine presentation uses the canonical image of the
localization spectrum. The triple maps are actual scheme pullback maps, and
the resulting gluing datum is mathlib's `Scheme.GlueData`.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped Matrix

noncomputable section

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- The actual affine quotient chart `U_I=Spec B_I`. -/
def chartScheme (I : ChartIndex (sig := sig) generators rank) : Scheme.{u} :=
  Spec (CommRingCat.of (ChartRing rank I P))

/-- Its canonical structure map to the coefficient spectrum. -/
def chartBase (I : ChartIndex (sig := sig) generators rank) :
    chartScheme P generators rank I ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (ChartRing rank I P)))

/-- The normalized marking matrix over the actual chart coordinate ring. -/
def chartMarkingMatrix (I : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    Matrix (Fin (rank s)) (Fin (generators s)) (ChartRing rank I P) :=
  fun a j => chartQuotient rank I P (markingEntry k I s a j)

/-- The new candidate basis consists of the indicated marking columns. -/
def changeMatrix (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    Matrix (Fin (rank s)) (Fin (rank s)) (ChartRing rank I P) :=
  fun a b => chartMarkingMatrix P generators rank I s a (J s b)

variable [Finite sig.SortType]

open Classical in
/-- All sortwise determinants must be invertible; rank-zero determinants are one. -/
def overlapDet (I J : ChartIndex (sig := sig) generators rank) : ChartRing rank I P :=
  letI : Fintype sig.SortType := Fintype.ofFinite _
  ∏ s, (changeMatrix P generators rank I J s).det

/-- The determinant open on the actual affine chart. -/
def overlapOpen (I J : ChartIndex (sig := sig) generators rank) :
    (chartScheme P generators rank I).Opens :=
  PrimeSpectrum.basicOpen (overlapDet P generators rank I J)

/-- The open overlap scheme. -/
def chartOverlap (I J : ChartIndex (sig := sig) generators rank) : Scheme.{u} :=
  (overlapOpen P generators rank I J).toScheme

/-- The determinant used by the actual open is the image of the ambient determinant. -/
theorem chartQuotient_overlapDet (I J : ChartIndex (sig := sig) generators rank) :
    chartQuotient rank I P (ambientOverlapDet (k := k) generators rank I J) =
      overlapDet P generators rank I J := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  unfold ambientOverlapDet overlapDet
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro s _
  exact (chartQuotient rank I P).map_det _

omit [Finite sig.SortType] in
/-- The selected marking columns give identity change matrices. API for the
identity overlap in Construction 6.4. -/
theorem changeMatrix_self (I : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    changeMatrix P generators rank I I s = 1 := by
  classical
  ext a b
  simp [changeMatrix, chartMarkingMatrix, markingEntry_selected, Matrix.one_apply]

/-- Identity basis changes have determinant one in every sort. -/
theorem overlapDet_self (I : ChartIndex (sig := sig) generators rank) :
    overlapDet P generators rank I I = 1 := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  simp [overlapDet, changeMatrix_self]

/-- The identity determinant open is the whole original affine quotient chart. -/
theorem overlapOpen_self (I : ChartIndex (sig := sig) generators rank) :
    overlapOpen P generators rank I I = ⊤ := by
  simp [overlapOpen, overlapDet_self]

/-- Localizing the Law quotient induces the actual map from the ambient localization. -/
def ambientToChartLocalization (I J : ChartIndex (sig := sig) generators rank) :
    Localization.Away (ambientOverlapDet (k := k) generators rank I J) →ₐ[k]
      Localization.Away (overlapDet P generators rank I J) := by
  let q : ChartAmbient k I →+* Localization.Away (overlapDet P generators rank I J) :=
    (algebraMap _ _).comp (chartQuotient rank I P).toRingHom
  have unit : IsUnit (q (ambientOverlapDet (k := k) generators rank I J)) := by
    change IsUnit (algebraMap _ _ (chartQuotient rank I P _))
    rw [chartQuotient_overlapDet]
    exact IsLocalization.Away.algebraMap_isUnit _
  refine { Localization.awayLift q _ unit with commutes' := ?_ }
  intro r
  change Localization.awayLift q _ unit (algebraMap k _ r) = _
  rw [IsScalarTower.algebraMap_apply k (ChartAmbient k I)]
  change IsLocalization.Away.lift _ unit (algebraMap _ _ (algebraMap k _ r)) = _
  rw [IsLocalization.Away.lift_eq]
  change algebraMap _ _ (chartQuotient rank I P (algebraMap k _ r)) = _
  rw [show chartQuotient rank I P (algebraMap k _ r) = algebraMap k _ r from
    (chartQuotient rank I P).commutes r]
  exact (IsScalarTower.algebraMap_apply k (ChartRing rank I P) _ r).symm

/-- The ambient-localization map really extends the original quotient map. -/
theorem ambientToChartLocalization_algebraMap (I J : ChartIndex (sig := sig) generators rank)
    (a : ChartAmbient k I) :
    ambientToChartLocalization P generators rank I J (algebraMap _ _ a) =
      algebraMap _ _ (chartQuotient rank I P a) := by
  dsimp only [ambientToChartLocalization, AlgHom.coe_mk, RingHom.coe_mk]
  simp only [IsLocalization.Away.lift_eq, RingHom.comp_apply]
  rfl

/-- Every fraction in a localized Law quotient has a lift to the original
ambient localization. This gives descent of the ambient inverse identities. -/
theorem ambientToChartLocalization_surjective
    (I J : ChartIndex (sig := sig) generators rank) :
    Function.Surjective (ambientToChartLocalization P generators rank I J) := by
  let d := ambientOverlapDet (k := k) generators rank I J
  let q : ChartAmbient k I →+* ChartRing rank I P := (chartQuotient rank I P).toRingHom
  letI : IsLocalization.Away (q d) (Localization.Away (overlapDet P generators rank I J)) := by
    change IsLocalization.Away (chartQuotient rank I P (ambientOverlapDet generators rank I J)) _
    rw [chartQuotient_overlapDet]
    infer_instance
  let f := IsLocalization.Away.map (Localization.Away d)
    (Localization.Away (overlapDet P generators rank I J)) q d
  have surj : Function.Surjective f := by
    apply (IsLocalization.Away.map_surjective_iff _ _ q d).mpr
    intro a
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨b, 0, by simpa using hb⟩
  have same : (ambientToChartLocalization P generators rank I J).toRingHom = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro a
    change ambientToChartLocalization P generators rank I J (algebraMap _ _ a) =
      f (algebraMap _ _ a)
    rw [ambientToChartLocalization_algebraMap]
    simp only [f, IsLocalization.Away.map, IsLocalization.map_eq]
    rfl
  change Function.Surjective (ambientToChartLocalization P generators rank I J).toRingHom
  rw [same]
  exact surj

/-- Passing to the localized Law quotient annihilates the extension of the
original residual ideal. API for descending the ambient coordinate change. -/
theorem ambientToChartLocalization_kills
    (I J : ChartIndex (sig := sig) generators rank) :
    Ideal.map (algebraMap (ChartAmbient k I)
      (Localization.Away (ambientOverlapDet (k := k) generators rank I J)))
        (chartLawIdeal rank I P) ≤
      RingHom.ker (ambientToChartLocalization P generators rank I J).toRingHom := by
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  change ambientToChartLocalization P generators rank I J (algebraMap _ _ a) = 0
  rw [ambientToChartLocalization_algebraMap]
  rw [show chartQuotient rank I P a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]

/-- The ambient coordinate change descends to the actual original Law quotient,
before extending the determinant denominators. -/
def chartCoefficientChange (I J : ChartIndex (sig := sig) generators rank) :
    ChartRing rank J P →ₐ[k] Localization.Away (overlapDet P generators rank I J) :=
  Ideal.Quotient.liftₐ (chartLawIdeal rank J P)
    ((ambientToChartLocalization P generators rank I J).comp
      ((ambientTransition (k := k) generators rank I J).toAlgHom.comp
        (IsScalarTower.toAlgHom k (ChartAmbient k J)
          (Localization.Away (ambientOverlapDet (k := k) generators rank J I))))) (by
    intro a ha
    apply ambientToChartLocalization_kills P generators rank I J
    rw [← ambientTransition_residualIdeal P generators rank I J]
    apply Ideal.mem_map_of_mem
    exact Ideal.mem_map_of_mem _ ha)

/-- The quotient coefficient map retains the original ambient coefficient formula. -/
theorem chartCoefficientChange_quotient
    (I J : ChartIndex (sig := sig) generators rank) (a : ChartAmbient k J) :
    chartCoefficientChange P generators rank I J (chartQuotient rank J P a) =
      ambientToChartLocalization P generators rank I J
        (ambientTransition (k := k) generators rank I J (algebraMap _ _ a)) := rfl

/-- The reverse quotient determinant is a unit under the descended coefficient map. -/
theorem chartCoefficientChange_reverseDet_isUnit
    (I J : ChartIndex (sig := sig) generators rank) :
    IsUnit (chartCoefficientChange P generators rank I J (overlapDet P generators rank J I)) := by
  rw [← chartQuotient_overlapDet P generators rank J I, chartCoefficientChange_quotient]
  exact ((IsLocalization.Away.algebraMap_isUnit
    (ambientOverlapDet (k := k) generators rank J I)).map
      (ambientTransition (k := k) generators rank I J).toRingHom).map
        (ambientToChartLocalization P generators rank I J).toRingHom

/-- The quotient change of coefficients extends to the actual determinant
localizations; it is constructed from the ambient Law-ideal equality. -/
def chartLocalizationMap (I J : ChartIndex (sig := sig) generators rank) :
    Localization.Away (overlapDet P generators rank J I) →ₐ[k]
      Localization.Away (overlapDet P generators rank I J) := by
  let f := chartCoefficientChange P generators rank I J
  let unit := chartCoefficientChange_reverseDet_isUnit P generators rank I J
  refine { Localization.awayLift f.toRingHom _ unit with commutes' := ?_ }
  intro r
  change IsLocalization.Away.lift _ unit (algebraMap k _ r) = _
  rw [IsScalarTower.algebraMap_apply k (ChartRing rank J P), IsLocalization.Away.lift_eq]
  exact f.commutes r

/-- The quotient-localization map extends the descended quotient coefficients. -/
theorem chartLocalizationMap_algebraMap
    (I J : ChartIndex (sig := sig) generators rank) (a : ChartRing rank J P) :
    chartLocalizationMap P generators rank I J (algebraMap _ _ a) =
      chartCoefficientChange P generators rank I J a := by
  dsimp only [chartLocalizationMap, AlgHom.coe_mk, RingHom.coe_mk]
  simp only [IsLocalization.Away.lift_eq]
  rfl

/-- The actual quotient map is induced by the original ambient coordinate change,
on all fractions as well as on the original coefficients. -/
theorem chartLocalizationMap_ambient
    (I J : ChartIndex (sig := sig) generators rank) :
    (chartLocalizationMap P generators rank I J).comp
        (ambientToChartLocalization P generators rank J I) =
      (ambientToChartLocalization P generators rank I J).comp
        (ambientTransition (k := k) generators rank I J).toAlgHom := by
  apply AlgHom.coe_ringHom_injective
  apply IsLocalization.ringHom_ext
    (Submonoid.powers (ambientOverlapDet (k := k) generators rank J I))
  apply RingHom.ext
  intro a
  change chartLocalizationMap P generators rank I J
    (ambientToChartLocalization P generators rank J I (algebraMap _ _ a)) = _
  rw [ambientToChartLocalization_algebraMap, chartLocalizationMap_algebraMap,
    chartCoefficientChange_quotient]
  rfl

/-- Application form of ambient compatibility for descending inverse identities. -/
theorem chartLocalizationMap_ambient_apply
    (I J : ChartIndex (sig := sig) generators rank)
    (a : Localization.Away (ambientOverlapDet (k := k) generators rank J I)) :
    chartLocalizationMap P generators rank I J (ambientToChartLocalization P generators rank J I a) =
      ambientToChartLocalization P generators rank I J
        (ambientTransition (k := k) generators rank I J a) :=
  AlgHom.congr_fun (chartLocalizationMap_ambient P generators rank I J) a

/-- Two successive reverse quotient basis changes are the identity on all fractions. -/
theorem chartLocalizationMap_comp_reverse
    (I J : ChartIndex (sig := sig) generators rank) :
    (chartLocalizationMap P generators rank I J).comp
      (chartLocalizationMap P generators rank J I) = AlgHom.id k _ := by
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := ambientToChartLocalization_surjective P generators rank I J x
  change chartLocalizationMap P generators rank I J
    (chartLocalizationMap P generators rank J I (ambientToChartLocalization P generators rank I J a)) = _
  rw [chartLocalizationMap_ambient_apply, chartLocalizationMap_ambient_apply,
    ← ambientTransition_reverse generators rank I J, AlgEquiv.apply_symm_apply]
  rfl

/-- Equality of residual ideals induces the ring change on the localized quotient charts. -/
def chartTransitionRing (I J : ChartIndex (sig := sig) generators rank) :
    Localization.Away (overlapDet P generators rank J I) ≃ₐ[k]
      Localization.Away (overlapDet P generators rank I J) :=
  AlgEquiv.ofAlgHom (chartLocalizationMap P generators rank I J)
    (chartLocalizationMap P generators rank J I)
    (chartLocalizationMap_comp_reverse P generators rank I J)
    (chartLocalizationMap_comp_reverse P generators rank J I)

/-- The actual quotient transition is induced by the original ambient coefficient change. -/
theorem chartTransitionRing_ambient (I J : ChartIndex (sig := sig) generators rank) :
    (chartTransitionRing P generators rank I J).toAlgHom.comp
        (ambientToChartLocalization P generators rank J I) =
      (ambientToChartLocalization P generators rank I J).comp
        (ambientTransition (k := k) generators rank I J).toAlgHom :=
  chartLocalizationMap_ambient P generators rank I J

/-- The quotient coordinate equivalence reverses when the two bases are exchanged. -/
theorem chartTransitionRing_reverse (I J : ChartIndex (sig := sig) generators rank) :
    (chartTransitionRing P generators rank I J).symm =
      chartTransitionRing P generators rank J I := by
  ext x
  rfl

/-- The quotient coordinate equivalence is the identity for an unchanged basis. -/
theorem chartTransitionRing_self (I : ChartIndex (sig := sig) generators rank) :
    chartTransitionRing P generators rank I I = AlgEquiv.refl := by
  ext x
  obtain ⟨a, rfl⟩ := ambientToChartLocalization_surjective P generators rank I I x
  change chartLocalizationMap P generators rank I I (ambientToChartLocalization P generators rank I I a) = _
  rw [chartLocalizationMap_ambient_apply, ambientTransition_self]
  rfl

/-- The candidate matrix on the actual quotient localization. -/
def localizedChartChangeMatrix (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    Matrix (Fin (rank s)) (Fin (rank s)) (Localization.Away (overlapDet P generators rank I J)) :=
  fun a b => algebraMap _ _ (changeMatrix P generators rank I J s a b)

/-- The ambient-to-quotient map carries each candidate matrix to the actual
quotient candidate, entry by entry. -/
theorem ambientToChartLocalization_changeMatrix
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    (localizedChangeMatrix (k := k) generators rank I J s).map
      (ambientToChartLocalization P generators rank I J).toRingHom =
        localizedChartChangeMatrix P generators rank I J s := by
  ext a b
  exact ambientToChartLocalization_algebraMap P generators rank I J _

/-- All actual quotient marking entries transform by the inverse candidate
matrix, retaining the original generating labels. -/
theorem chartTransitionRing_marking
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType)
    (a : Fin (rank s)) (j : Fin (generators s)) :
    chartTransitionRing P generators rank I J
      (algebraMap _ _ (chartMarkingMatrix P generators rank J s a j)) =
      ∑ b, (localizedChartChangeMatrix P generators rank I J s)⁻¹ a b *
        algebraMap _ _ (chartMarkingMatrix P generators rank I s b j) := by
  change chartLocalizationMap P generators rank I J
    (algebraMap _ _ (chartQuotient rank J P (markingEntry k J s a j))) = _
  rw [chartLocalizationMap_algebraMap, chartCoefficientChange_quotient,
    ambientTransition_marking, map_sum]
  have inverse : ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹).map
      (ambientToChartLocalization P generators rank I J).toRingHom =
      (localizedChartChangeMatrix P generators rank I J s)⁻¹ := by
    rw [map_matrix_inv _ _ (localizedChangeMatrix_det_isUnit generators rank I J s),
      ambientToChartLocalization_changeMatrix]
  apply Finset.sum_congr rfl
  intro b _
  rw [map_mul, ambientToChartLocalization_algebraMap]
  rw [show ambientToChartLocalization P generators rank I J
      ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹ a b) =
        (localizedChartChangeMatrix P generators rank I J s)⁻¹ a b from congrFun (congrFun inverse a) b]
  rfl

/-- Every quotient-localization point specializes the actual ambient basis
change to a marking-preserving isomorphism of the two normalized free objects. -/
theorem chartLocalizationMarkedComparison
    {R : Type u} [CommRing R] [Algebra k R]
    (I J : ChartIndex (sig := sig) generators rank)
    (f : Localization.Away (overlapDet P generators rank I J) →ₐ[k] R) :
    ∃ e : (realizationOfChartHom k J P
        (f.comp (chartCoefficientChange P generators rank I J))).val.realization ≅
      (realizationOfChartHom k I P (f.comp (IsScalarTower.toAlgHom k (ChartRing rank I P)
        (Localization.Away (overlapDet P generators rank I J))))).val.realization,
      ∀ (s : sig.SortType) (x : Fin (generators s) → R),
        e.hom.onSort s ((realizationOfChartHom k J P
          (f.comp (chartCoefficientChange P generators rank I J))).val.marking s x) =
        (realizationOfChartHom k I P (f.comp (IsScalarTower.toAlgHom k (ChartRing rank I P)
          (Localization.Away (overlapDet P generators rank I J))))).val.marking s x := by
  let raw := f.toRingHom.comp (ambientToChartLocalization P generators rank I J).toRingHom
  let pI := f.comp (IsScalarTower.toAlgHom k (ChartRing rank I P)
    (Localization.Away (overlapDet P generators rank I J)))
  let pJ := f.comp (chartCoefficientChange P generators rank I J)
  have h : ∃ e : freeStructure rank R (fun z => raw
        (ambientTransition (k := k) generators rank I J (algebraMap _ _ (operationEntry k J z)))) ≅
      freeStructure rank R (fun z => raw (algebraMap _ _ (operationEntry k I z))),
      ∀ (s : sig.SortType) (x : Fin (generators s) → R), e.hom.onSort s
        ((Matrix.mulVecLin (fun a j => raw (ambientTransition (k := k) generators rank I J
          (algebraMap _ _ (markingEntry k J s a j))))) x) =
        (Matrix.mulVecLin (fun a j => raw (algebraMap _ _ (markingEntry k I s a j)))) x :=
    ⟨ambientTransitionSpecializeIso generators rank I J raw,
      ambientTransitionSpecializeIso_marking generators rank I J raw⟩
  have cI : (fun z => raw (algebraMap _ _ (operationEntry k I z))) =
      fun z => assignmentOfChartHom k I P pI (Sum.inr z) := by
    funext z
    change f (ambientToChartLocalization P generators rank I J (algebraMap _ _ (operationEntry k I z))) =
      f (algebraMap _ _ (chartQuotient rank I P (operationEntry k I z)))
    rw [ambientToChartLocalization_algebraMap]
  have cJ : (fun z => raw (ambientTransition (k := k) generators rank I J
        (algebraMap _ _ (operationEntry k J z)))) =
      fun z => assignmentOfChartHom k J P pJ (Sum.inr z) := by
    funext z
    change f (ambientToChartLocalization P generators rank I J
      (ambientTransition (k := k) generators rank I J (algebraMap _ _ (operationEntry k J z)))) =
      f (chartCoefficientChange P generators rank I J (chartQuotient rank J P (operationEntry k J z)))
    rw [chartCoefficientChange_quotient]
  have mI (s : sig.SortType) (a : Fin (rank s)) (j : Fin (generators s)) :
      raw (algebraMap _ _ (markingEntry k I s a j)) =
      MvPolynomial.aeval (assignmentOfChartHom k I P pI) (markingEntry k I s a j) := by
    rw [aeval_assignmentOfChartHom]
    change f (ambientToChartLocalization P generators rank I J (algebraMap _ _ _)) =
      f (algebraMap _ _ (chartQuotient rank I P _))
    rw [ambientToChartLocalization_algebraMap]
  have mJ (s : sig.SortType) (a : Fin (rank s)) (j : Fin (generators s)) :
      raw (ambientTransition (k := k) generators rank I J (algebraMap _ _ (markingEntry k J s a j))) =
      MvPolynomial.aeval (assignmentOfChartHom k J P pJ) (markingEntry k J s a j) := by
    rw [aeval_assignmentOfChartHom]
    change f (ambientToChartLocalization P generators rank I J
      (ambientTransition (k := k) generators rank I J (algebraMap _ _ _))) =
        f (chartCoefficientChange P generators rank I J (chartQuotient rank J P _))
    rw [chartCoefficientChange_quotient]
  rw [cI, cJ] at h
  simp only [mI, mJ] at h
  exact h

/-- The determinant open has the canonical affine localization presentation. -/
def chartOverlapSpecIso (I J : ChartIndex (sig := sig) generators rank) :
    chartOverlap P generators rank I J ≅
      Spec (CommRingCat.of (Localization.Away (overlapDet P generators rank I J))) := by
  let f := Spec.map (CommRingCat.ofHom
    (algebraMap (ChartRing rank I P) (Localization.Away (overlapDet P generators rank I J))))
  exact (IsOpenImmersion.isoOfRangeEq f (overlapOpen P generators rank I J).ι (by
    rw [Scheme.Opens.range_ι]
    exact PrimeSpectrum.localization_away_comap_range _ _)).symm

/-- The affine localization presentation commutes with the actual determinant-open
immersion. API for the coefficient structure map in Construction 6.4. -/
theorem chartOverlapSpecIso_ι (I J : ChartIndex (sig := sig) generators rank) :
    (chartOverlapSpecIso P generators rank I J).hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap (ChartRing rank I P)
        (Localization.Away (overlapDet P generators rank I J)))) =
      (overlapOpen P generators rank I J).ι := by
  simp only [chartOverlapSpecIso, Iso.symm_hom, IsOpenImmersion.isoOfRangeEq_inv_fac]

/-- The localization presentation retains the original coefficient map. -/
theorem chartOverlapSpecIso_base (I J : ChartIndex (sig := sig) generators rank) :
    (chartOverlapSpecIso P generators rank I J).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap k (Localization.Away (overlapDet P generators rank I J)))) =
      (overlapOpen P generators rank I J).ι ≫ chartBase P generators rank I := by
  rw [← chartOverlapSpecIso_ι P generators rank I J, Category.assoc]
  unfold chartBase
  rw [← Spec.map_comp]
  congr 2

/-- The induced open isomorphism after imposing the original Laws. -/
def chartTransition (I J : ChartIndex (sig := sig) generators rank) :
    chartOverlap P generators rank I J ≅ chartOverlap P generators rank J I :=
  chartOverlapSpecIso P generators rank I J ≪≫
    Scheme.Spec.mapIso (chartTransitionRing P generators rank I J).toRingEquiv.toCommRingCatIso.op ≪≫
    (chartOverlapSpecIso P generators rank J I).symm

/-- The open transition is precisely spectrum of the quotient transition ring map. -/
theorem chartTransition_spec (I J : ChartIndex (sig := sig) generators rank) :
    (chartOverlapSpecIso P generators rank I J).hom ≫
        Spec.map (CommRingCat.ofHom (chartTransitionRing P generators rank I J).toRingHom) =
      (chartTransition P generators rank I J).hom ≫
        (chartOverlapSpecIso P generators rank J I).hom := by
  simp only [chartTransition, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rfl

/-- On affine spectra, the open transition followed by the target-chart
immersion is the descended quotient coefficient map. -/
theorem chartTransition_ι (I J : ChartIndex (sig := sig) generators rank) :
    (chartOverlapSpecIso P generators rank I J).hom ≫
      Spec.map (CommRingCat.ofHom (chartCoefficientChange P generators rank I J).toRingHom) =
      (chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι := by
  have coefficients : CommRingCat.ofHom (chartCoefficientChange P generators rank I J).toRingHom =
      CommRingCat.ofHom (algebraMap (ChartRing rank J P)
        (Localization.Away (overlapDet P generators rank J I))) ≫
      CommRingCat.ofHom (chartTransitionRing P generators rank I J).toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (chartLocalizationMap_algebraMap P generators rank I J a).symm
  rw [coefficients, Spec.map_comp, ← Category.assoc, chartTransition_spec, Category.assoc,
    chartOverlapSpecIso_ι]

/-- Every coordinate transition lies over the original coefficient spectrum. -/
theorem chartTransition_base (I J : ChartIndex (sig := sig) generators rank) :
    (chartTransition P generators rank I J).hom ≫
        (overlapOpen P generators rank J I).ι ≫ chartBase P generators rank J =
      (overlapOpen P generators rank I J).ι ≫ chartBase P generators rank I := by
  rw [← chartOverlapSpecIso_base P generators rank J I, ← Category.assoc,
    ← chartTransition_spec, Category.assoc, ← Spec.map_comp]
  rw [← chartOverlapSpecIso_base P generators rank I J]
  congr 2
  ext r
  exact (chartTransitionRing P generators rank I J).commutes r

/-- A chart does not change under its identity basis change. -/
theorem chartTransition_self (I : ChartIndex (sig := sig) generators rank) :
    (chartTransition P generators rank I I).hom = 𝟙 _ := by
  unfold chartTransition
  rw [chartTransitionRing_self]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  change (chartOverlapSpecIso P generators rank I I).hom ≫
    Scheme.Spec.map (𝟙 _) ≫ (chartOverlapSpecIso P generators rank I I).inv = _
  simp

/-- Reversing the chosen bases gives the inverse open isomorphism. -/
theorem chartTransition_reverse (I J : ChartIndex (sig := sig) generators rank) :
    (chartTransition P generators rank I J).symm = chartTransition P generators rank J I := by
  apply Iso.ext
  simp only [chartTransition, Iso.symm_hom, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_inv, Functor.mapIso_inv, Functor.mapIso_hom, Category.assoc]
  rfl

/-- The third candidate determinant transforms by the unit determinant of
the inverse basis change. This is the determinant calculation in Construction 6.4. -/
theorem ambientTransition_overlapDet (I J K : ChartIndex (sig := sig) generators rank) :
    ambientTransition (k := k) generators rank I J
      (algebraMap _ _ (ambientOverlapDet (k := k) generators rank J K)) =
      (letI : Fintype sig.SortType := Fintype.ofFinite _
       ∏ s, ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹).det) *
        algebraMap _ _ (ambientOverlapDet (k := k) generators rank I K) := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  change ambientTransition (k := k) generators rank I J
    ((algebraMap (ChartAmbient k J)
      (Localization.Away (ambientOverlapDet (k := k) generators rank J I)))
        (∏ s, Matrix.det (fun a b => markingEntry k J s a (K s b)))) =
      (∏ s, ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹).det) *
        (algebraMap (ChartAmbient k I)
          (Localization.Away (ambientOverlapDet (k := k) generators rank I J)))
            (∏ s, Matrix.det (fun a b => markingEntry k I s a (K s b)))
  rw [map_prod, map_prod, map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro s _
  rw [(algebraMap (ChartAmbient k J)
    (Localization.Away (ambientOverlapDet (k := k) generators rank J I))).map_det,
    (ambientTransition (k := k) generators rank I J).map_det,
    (algebraMap (ChartAmbient k I)
      (Localization.Away (ambientOverlapDet (k := k) generators rank I J))).map_det,
    ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext a c
  exact ambientTransition_marking generators rank I J s a (K s c)

/-- The third quotient determinant has the same transform, using the image of
the ambient inverse determinant as its invertible coefficient. -/
theorem chartCoefficientChange_overlapDet
    (I J K : ChartIndex (sig := sig) generators rank) :
    chartCoefficientChange P generators rank I J (overlapDet P generators rank J K) =
      ambientToChartLocalization P generators rank I J
        (letI : Fintype sig.SortType := Fintype.ofFinite _
         ∏ s, ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹).det) *
      algebraMap _ _ (overlapDet P generators rank I K) := by
  rw [← chartQuotient_overlapDet P generators rank J K,
    chartCoefficientChange_quotient, ambientTransition_overlapDet, map_mul,
    ambientToChartLocalization_algebraMap, chartQuotient_overlapDet]

/-- The coefficient multiplying the third quotient determinant is a unit. -/
theorem chartInverseDet_isUnit
    (I J : ChartIndex (sig := sig) generators rank) :
    IsUnit (ambientToChartLocalization P generators rank I J
      (letI : Fintype sig.SortType := Fintype.ofFinite _
       ∏ s, ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹).det)) := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  apply IsUnit.map
  apply IsUnit.prod_iff.mpr
  intro s _
  exact Matrix.isUnit_nonsing_inv_det_iff.mpr
    (localizedChangeMatrix_det_isUnit generators rank I J s)

/-- The open where a third generating set is a basis is exactly transported
by the transition, rather than merely included in the other overlap. -/
theorem chartTransition_thirdOverlap (I J K : ChartIndex (sig := sig) generators rank) :
    (chartTransition P generators rank I J).hom ⁻¹ᵁ
        ((overlapOpen P generators rank J I).ι ⁻¹ᵁ overlapOpen P generators rank J K) =
      (overlapOpen P generators rank I J).ι ⁻¹ᵁ overlapOpen P generators rank I K := by
  have basic : PrimeSpectrum.basicOpen
        (chartCoefficientChange P generators rank I J (overlapDet P generators rank J K)) =
      PrimeSpectrum.basicOpen (algebraMap (ChartRing rank I P)
        (Localization.Away (overlapDet P generators rank I J)) (overlapDet P generators rank I K)) := by
    rw [chartCoefficientChange_overlapDet, PrimeSpectrum.basicOpen_mul]
    have unitOpen : PrimeSpectrum.basicOpen
        (ambientToChartLocalization P generators rank I J
          (letI : Fintype sig.SortType := Fintype.ofFinite _
           ∏ s, ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹).det)) = ⊤ := by
      apply TopologicalSpace.Opens.ext
      apply Set.ext
      intro p
      change (_ ∉ p.asIdeal) ↔ True
      constructor
      · intro _; trivial
      · intro _ mem
        exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ mem
          (chartInverseDet_isUnit P generators rank I J))
    rw [unitOpen, top_inf_eq]
  apply TopologicalSpace.Opens.ext
  apply (Set.preimage_injective.mpr
    (chartOverlapSpecIso P generators rank I J).inv.homeomorph.surjective)
  change ((chartOverlapSpecIso P generators rank I J).inv ≫
      (chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι) ⁻¹'
        (overlapOpen P generators rank J K : Set _) =
    ((chartOverlapSpecIso P generators rank I J).inv ≫ (overlapOpen P generators rank I J).ι) ⁻¹'
      (overlapOpen P generators rank I K : Set _)
  rw [← chartTransition_ι, ← chartOverlapSpecIso_ι P generators rank I J]
  simp only [Iso.inv_hom_id_assoc]
  change (PrimeSpectrum.basicOpen
    (chartCoefficientChange P generators rank I J (overlapDet P generators rank J K)) :
      Set (PrimeSpectrum (Localization.Away (overlapDet P generators rank I J)))) =
      (PrimeSpectrum.basicOpen (algebraMap (ChartRing rank I P)
        (Localization.Away (overlapDet P generators rank I J)) (overlapDet P generators rank I K)) :
          Set (PrimeSpectrum (Localization.Away (overlapDet P generators rank I J))))
  exact congrArg SetLike.coe basic

/-- The transition on actual triple intersections, in the orientation used
by mathlib's `Scheme.GlueData`. -/
def chartTripleTransition (I J K : ChartIndex (sig := sig) generators rank) :
    pullback (overlapOpen P generators rank I J).ι (overlapOpen P generators rank I K).ι ⟶
      pullback (overlapOpen P generators rank J K).ι (overlapOpen P generators rank J I).ι := by
  let f := pullback.fst (overlapOpen P generators rank I J).ι
    (overlapOpen P generators rank I K).ι ≫ (chartTransition P generators rank I J).hom
  have range_in : Set.range (f ≫ (overlapOpen P generators rank J I).ι) ⊆
      Set.range (overlapOpen P generators rank J K).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change (pullback.fst (overlapOpen P generators rank I J).ι
      (overlapOpen P generators rank I K).ι) x ∈ (chartTransition P generators rank I J).hom ⁻¹ᵁ
      ((overlapOpen P generators rank J I).ι ⁻¹ᵁ overlapOpen P generators rank J K)
    rw [chartTransition_thirdOverlap]
    change (pullback.fst (overlapOpen P generators rank I J).ι
      (overlapOpen P generators rank I K).ι ≫ (overlapOpen P generators rank I J).ι) x ∈
      overlapOpen P generators rank I K
    rw [pullback.condition]
    exact ((pullback.snd (overlapOpen P generators rank I J).ι
      (overlapOpen P generators rank I K).ι) x).property
  exact pullback.lift (IsOpenImmersion.lift (overlapOpen P generators rank J K).ι
    (f ≫ (overlapOpen P generators rank J I).ι) range_in) f
      (IsOpenImmersion.lift_fac _ _ _)

/-- The triple-intersection map restricts to the stated pairwise transition. -/
theorem chartTripleTransition_fac (I J K : ChartIndex (sig := sig) generators rank) :
    chartTripleTransition P generators rank I J K ≫ pullback.snd _ _ =
      pullback.fst _ _ ≫ (chartTransition P generators rank I J).hom := by
  exact pullback.lift_snd _ _ _

omit [Finite sig.SortType] in
/-- The original ring map corresponding to a morphism into an affine spectrum,
read using mathlib's global-sections/spectrum adjunction. -/
def schemeSpecRingHom {X : Scheme.{u}} (A : CommRingCat.{u}) (f : X ⟶ Spec A) :
    A →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso A).inv ≫ f.appTop).hom

omit [Finite sig.SortType] in
/-- Ring maps read from an affine-spectrum target determine the original scheme
morphism, on every test scheme. -/
theorem schemeSpecRingHom_injective {X : Scheme.{u}} (A : CommRingCat.{u}) :
    Function.Injective (schemeSpecRingHom A (X := X)) := by
  intro f g h
  apply AlgebraicGeometry.ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso A).inv]
  exact CommRingCat.hom_ext h

omit [Finite sig.SortType] in
/-- Postcomposing a scheme point with a spectrum map composes the actual
coordinate-ring maps in the opposite direction. -/
theorem schemeSpecRingHom_spec_comp {X : Scheme.{u}} {A B : CommRingCat.{u}}
    (f : X ⟶ Spec B) (g : A ⟶ B) :
    schemeSpecRingHom A (f ≫ Spec.map g) =
      (schemeSpecRingHom B f).comp g.hom := by
  change ((Scheme.ΓSpecIso A).inv ≫ (f ≫ Spec.map g).appTop).hom =
    (g ≫ (Scheme.ΓSpecIso B).inv ≫ f.appTop).hom
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]

omit [Finite sig.SortType] in
/-- A coefficient-spectrum map supplies the actual coefficient algebra on all
global sections of a test scheme. -/
def schemeBaseAlgebra {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) :
    Algebra k Γ(X, ⊤) :=
  (schemeSpecRingHom (CommRingCat.of k) b).toAlgebra

omit [Finite sig.SortType] in
/-- A chart morphism over the coefficient spectrum gives the original quotient
algebra point over global sections, with no affine restriction on its source. -/
def schemeChartPoint {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))
    (I : ChartIndex (sig := sig) generators rank) (f : X ⟶ chartScheme P generators rank I)
    (hf : f ≫ chartBase P generators rank I = b) :
    letI := schemeBaseAlgebra b
    ChartRing rank I P →ₐ[k] Γ(X, ⊤) := by
  letI := schemeBaseAlgebra b
  refine { schemeSpecRingHom (CommRingCat.of (ChartRing rank I P)) f with commutes' := ?_ }
  intro r
  have h := congrArg (schemeSpecRingHom (CommRingCat.of k)) hf
  rw [chartBase, schemeSpecRingHom_spec_comp] at h
  exact RingHom.congr_fun h r

omit [Finite sig.SortType] in
/-- A marking-preserving isomorphism of two normalized free chart points fixes
all selected basis vectors, hence determines the original quotient-algebra map.
This is the affine rigidity API used to compare changes on triple overlaps. -/
theorem chartHom_eq_of_marked_iso
    {R : Type u} [CommRing R] [Algebra k R]
    (I : ChartIndex (sig := sig) generators rank)
    (f g : ChartRing rank I P →ₐ[k] R)
    (e : (realizationOfChartHom k I P f).val.realization ≅
      (realizationOfChartHom k I P g).val.realization)
    (marking : ∀ (s : sig.SortType) (x : Fin (generators s) → R),
      e.hom.onSort s ((realizationOfChartHom k I P f).val.marking s x) =
        (realizationOfChartHom k I P g).val.marking s x) : f = g := by
  classical
  have fixes (s : sig.SortType) : e.hom.onSort s = LinearMap.id := by
    apply (freeBasis rank R s).ext
    intro a
    have h := marking s (Pi.single (I s a) 1)
    rw [(realizationOfChartHom k I P f).property.1 s a,
      (realizationOfChartHom k I P g).property.1 s a] at h
    exact h
  have coordinates : (realizationOfChartHom k I P f).val.coordinates I =
      (realizationOfChartHom k I P g).val.coordinates I := by
    funext z
    cases z with
    | inl z =>
      obtain ⟨s, a, j⟩ := z
      have h := marking s (Pi.single j.1 1)
      rw [fixes] at h
      exact congrFun h a
    | inr z =>
      obtain ⟨op, b, v⟩ := z
      cases op with
      | inl t =>
        have h := e.hom.preservesTotal t (fun i => freeBasis rank R i.1 (v i))
        simp only [fixes] at h
        exact congrFun h b
      | inr q =>
        have h := e.hom.preservesQuantity q (fun i => freeBasis rank R i.1 (v i))
        simp only [fixes] at h
        exact congrFun h b
  have assignments : assignmentOfChartHom k I P f = assignmentOfChartHom k I P g := by
    simpa only [realizationOfChartHom, coordinates_dataOfAssignment] using coordinates
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  change (f.comp (chartQuotient rank I P)) a = (g.comp (chartQuotient rank I P)) a
  rw [← aeval_assignmentOfChartHom, ← aeval_assignmentOfChartHom, assignments]

omit [Finite sig.SortType] in
/-- Actual marking-preserving normalized tensor isomorphisms determine scheme
maps into an original quotient chart. API for the scheme cocycle comparison. -/
theorem schemeChartHom_eq_of_marked_iso {X : Scheme.{u}}
    (b : X ⟶ Spec (CommRingCat.of k))
    (I : ChartIndex (sig := sig) generators rank)
    (f g : X ⟶ chartScheme P generators rank I)
    (hf : f ≫ chartBase P generators rank I = b)
    (hg : g ≫ chartBase P generators rank I = b)
    (e : letI := schemeBaseAlgebra b
      (realizationOfChartHom k I P (schemeChartPoint P generators rank b I f hf)).val.realization ≅
        (realizationOfChartHom k I P (schemeChartPoint P generators rank b I g hg)).val.realization)
    (marking : letI := schemeBaseAlgebra b
      ∀ (s : sig.SortType) (x : Fin (generators s) → Γ(X, ⊤)),
        e.hom.onSort s
          ((realizationOfChartHom k I P (schemeChartPoint P generators rank b I f hf)).val.marking s x) =
            (realizationOfChartHom k I P (schemeChartPoint P generators rank b I g hg)).val.marking s x) :
    f = g := by
  letI := schemeBaseAlgebra b
  apply schemeSpecRingHom_injective (CommRingCat.of (ChartRing rank I P))
  exact congrArg AlgHom.toRingHom (chartHom_eq_of_marked_iso P generators rank I
    (schemeChartPoint P generators rank b I f hf) (schemeChartPoint P generators rank b I g hg) e marking)

/-- Pulling an actual overlap map to any test scheme gives the original
marking-preserving normalized free comparison over global sections. -/
theorem schemeOverlapMarkedComparison {X : Scheme.{u}}
    (b : X ⟶ Spec (CommRingCat.of k))
    (I J : ChartIndex (sig := sig) generators rank)
    (h : X ⟶ chartOverlap P generators rank I J)
    (fI : X ⟶ chartScheme P generators rank I)
    (fJ : X ⟶ chartScheme P generators rank J)
    (hI : h ≫ (overlapOpen P generators rank I J).ι = fI)
    (hJ : h ≫ (chartTransition P generators rank I J).hom ≫
      (overlapOpen P generators rank J I).ι = fJ)
    (hfI : fI ≫ chartBase P generators rank I = b)
    (hfJ : fJ ≫ chartBase P generators rank J = b) :
    letI := schemeBaseAlgebra b
    ∃ e : (realizationOfChartHom k J P
        (schemeChartPoint P generators rank b J fJ hfJ)).val.realization ≅
      (realizationOfChartHom k I P
        (schemeChartPoint P generators rank b I fI hfI)).val.realization,
      ∀ (s : sig.SortType) (x : Fin (generators s) → Γ(X, ⊤)),
        e.hom.onSort s ((realizationOfChartHom k J P
          (schemeChartPoint P generators rank b J fJ hfJ)).val.marking s x) =
        (realizationOfChartHom k I P
          (schemeChartPoint P generators rank b I fI hfI)).val.marking s x := by
  letI := schemeBaseAlgebra b
  let L := CommRingCat.of (Localization.Away (overlapDet P generators rank I J))
  let q := h ≫ (chartOverlapSpecIso P generators rank I J).hom
  have base : q ≫ Spec.map (CommRingCat.ofHom (algebraMap k L)) = b := by
    dsimp only [q, L]
    rw [Category.assoc, chartOverlapSpecIso_base, ← Category.assoc, hI, hfI]
  have scalar := congrArg (schemeSpecRingHom (CommRingCat.of k)) base
  rw [schemeSpecRingHom_spec_comp] at scalar
  let f : Localization.Away (overlapDet P generators rank I J) →ₐ[k] Γ(X, ⊤) :=
    { schemeSpecRingHom L q with commutes' := fun r => RingHom.congr_fun scalar r }
  have pointI : schemeChartPoint P generators rank b I fI hfI =
      f.comp (IsScalarTower.toAlgHom k (ChartRing rank I P)
        (Localization.Away (overlapDet P generators rank I J))) := by
    have square : q ≫ Spec.map (CommRingCat.ofHom (algebraMap (ChartRing rank I P) L)) = fI := by
      dsimp only [q, L]
      rw [Category.assoc, chartOverlapSpecIso_ι, hI]
    have equation := congrArg (schemeSpecRingHom (CommRingCat.of (ChartRing rank I P))) square
    rw [schemeSpecRingHom_spec_comp] at equation
    apply AlgHom.coe_ringHom_injective
    exact equation.symm
  have pointJ : schemeChartPoint P generators rank b J fJ hfJ =
      f.comp (chartCoefficientChange P generators rank I J) := by
    have square : q ≫ Spec.map (CommRingCat.ofHom
        (chartCoefficientChange P generators rank I J).toRingHom) = fJ := by
      dsimp only [q]
      rw [Category.assoc, chartTransition_ι, hJ]
    have equation := congrArg (schemeSpecRingHom (CommRingCat.of (ChartRing rank J P))) square
    rw [schemeSpecRingHom_spec_comp] at equation
    apply AlgHom.coe_ringHom_injective
    exact equation.symm
  have comparison := chartLocalizationMarkedComparison P generators rank I J f
  rw [← pointI, ← pointJ] at comparison
  exact comparison

/-- The triple change followed by the next chart immersion is the original
pairwise change followed by its target immersion. -/
theorem chartTripleTransition_toChart
    (I J K : ChartIndex (sig := sig) generators rank) :
    chartTripleTransition P generators rank I J K ≫
      pullback.fst (overlapOpen P generators rank J K).ι (overlapOpen P generators rank J I).ι ≫
        (overlapOpen P generators rank J K).ι =
      pullback.fst (overlapOpen P generators rank I J).ι (overlapOpen P generators rank I K).ι ≫
        (chartTransition P generators rank I J).hom ≫ (overlapOpen P generators rank J I).ι := by
  rw [pullback.condition, ← Category.assoc, chartTripleTransition_fac, Category.assoc]

/-- Three consecutive changes return the actual triple intersection identically. -/
theorem chartTripleTransition_cocycle (I J K : ChartIndex (sig := sig) generators rank) :
    chartTripleTransition P generators rank I J K ≫
      chartTripleTransition P generators rank J K I ≫
        chartTripleTransition P generators rank K I J = 𝟙 _ := by
  let t0 := chartTripleTransition P generators rank I J K
  let t1 := chartTripleTransition P generators rank J K I
  let t2 := chartTripleTransition P generators rank K I J
  let a0 := pullback.fst (overlapOpen P generators rank I J).ι (overlapOpen P generators rank I K).ι
  let a1 := t0 ≫ pullback.fst (overlapOpen P generators rank J K).ι (overlapOpen P generators rank J I).ι
  let a2 := t0 ≫ t1 ≫ pullback.fst (overlapOpen P generators rank K I).ι (overlapOpen P generators rank K J).ι
  let a3 := t0 ≫ t1 ≫ t2 ≫ a0
  let q0 := a0 ≫ (overlapOpen P generators rank I J).ι
  let q1 := a1 ≫ (overlapOpen P generators rank J K).ι
  let q2 := a2 ≫ (overlapOpen P generators rank K I).ι
  let q3 := a3 ≫ (overlapOpen P generators rank I J).ι
  let b := q0 ≫ chartBase P generators rank I
  have h01 : a0 ≫ (chartTransition P generators rank I J).hom ≫
      (overlapOpen P generators rank J I).ι = q1 := by
    simpa only [a0, q1, a1, t0, Category.assoc] using
      (chartTripleTransition_toChart P generators rank I J K).symm
  have h12 : a1 ≫ (chartTransition P generators rank J K).hom ≫
      (overlapOpen P generators rank K J).ι = q2 := by
    simpa only [a1, a2, q2, t1, Category.assoc] using congrArg (fun f => t0 ≫ f)
      (chartTripleTransition_toChart P generators rank J K I).symm
  have h23 : a2 ≫ (chartTransition P generators rank K I).hom ≫
      (overlapOpen P generators rank I K).ι = q3 := by
    simpa only [a2, a3, a0, q3, t2, Category.assoc] using congrArg (fun f => (t0 ≫ t1) ≫ f)
      (chartTripleTransition_toChart P generators rank K I J).symm
  have hf1 : q1 ≫ chartBase P generators rank J = b := by
    rw [← h01]
    simpa only [b, q0, Category.assoc] using congrArg (fun f => a0 ≫ f)
      (chartTransition_base P generators rank I J)
  have hf2 : q2 ≫ chartBase P generators rank K = b := by
    calc
      q2 ≫ chartBase P generators rank K = q1 ≫ chartBase P generators rank J := by
        rw [← h12]
        simpa only [q1, Category.assoc] using congrArg (fun f => a1 ≫ f)
          (chartTransition_base P generators rank J K)
      _ = b := hf1
  have hf3 : q3 ≫ chartBase P generators rank I = b := by
    calc
      q3 ≫ chartBase P generators rank I = q2 ≫ chartBase P generators rank K := by
        rw [← h23]
        simpa only [q2, Category.assoc] using congrArg (fun f => a2 ≫ f)
          (chartTransition_base P generators rank K I)
      _ = b := hf2
  letI := schemeBaseAlgebra b
  obtain ⟨e01, m01⟩ := schemeOverlapMarkedComparison P generators rank b I J a0 q0 q1 rfl h01 rfl hf1
  obtain ⟨e12, m12⟩ := schemeOverlapMarkedComparison P generators rank b J K a1 q1 q2 rfl h12 hf1 hf2
  obtain ⟨e23, m23⟩ := schemeOverlapMarkedComparison P generators rank b K I a2 q2 q3 rfl h23 hf2 hf3
  have equal : q3 = q0 := by
    apply schemeChartHom_eq_of_marked_iso P generators rank b I q3 q0 hf3 rfl
      (e23 ≪≫ e12 ≪≫ e01)
    intro s x
    change e01.hom.onSort s (e12.hom.onSort s (e23.hom.onSort s
      ((realizationOfChartHom k I P (schemeChartPoint P generators rank b I q3 hf3)).val.marking s x))) = _
    rw [m23, m12, m01]
  apply (cancel_mono q0).mp
  simpa only [q3, q0, a3, a0, t0, t1, t2, Category.assoc, Category.id_comp] using equal

/-- The actual gluing datum uses the explicit affine quotient charts,
determinant opens, and transition maps; the index is the original chart type. -/
def markedGlueData : Scheme.GlueData where
  J := ChartIndex (sig := sig) generators rank
  U := chartScheme P generators rank
  V ij := chartOverlap P generators rank ij.1 ij.2
  f i j := (overlapOpen P generators rank i j).ι
  f_id I := by
    change IsIso (overlapOpen P generators rank I I).ι
    rw [overlapOpen_self]
    exact (chartScheme P generators rank I).topIso.isIso_hom
  t i j := (chartTransition P generators rank i j).hom
  t_id := chartTransition_self P generators rank
  t' := chartTripleTransition P generators rank
  t_fac := chartTripleTransition_fac P generators rank
  cocycle := chartTripleTransition_cocycle P generators rank
  f_open _ _ := inferInstance


end

end SHIGURE.RealizationFamilies.Marked
