import Formal.SHIGURE.Part2.Marked.MarkedScheme
import Formal.SHIGURE.Part2.Marked.LineProjectiveCharts
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # The two-generator rank-one marked schemes

Example 6.6 compares the original glued normalized marking charts with
the genuine standard opens on the projective spectrum. The integer
marking `(2,3)` exhibits why its selected bases must be allowed locally.

## Implementation notes

The comparison uses the original determinant localization rings and the
degree-zero homogeneous localization of the product of the two selected
coordinates. Agreement on their coefficient and marking generators proves
that the gluing uses the original transition maps.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open scoped Matrix

noncomputable section

namespace Examples

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The empty primitive signature for Example 6.6, in the fixed small universe. -/
def lineSignature : Signature.{u} where
  SortType := PUnit.{u + 1}
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity := PEmpty.elim
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim
  quantityArity := PEmpty.elim

/-- The example has exactly one sort, independently of the coefficient universe. -/
instance : Finite lineSignature.{u}.SortType := by
  change Finite PUnit.{u + 1}
  infer_instance

/-- The singleton sort has its canonical inhabitant and uniqueness witness. -/
instance : Unique lineSignature.{u}.SortType := by
  change Unique PUnit.{u + 1}
  infer_instance

/-- No Law is imposed on the single line-bundle carrier. -/
def lineLaws (k : Type u) [CommRing k] : AffineLawPresentation k lineSignature.{u} where
  tensorIndex := PEmpty
  tensorLaw := PEmpty.elim
  polynomialIndex := PEmpty
  inputs := PEmpty.elim
  output := PEmpty.elim
  polynomialLaw i := nomatch i

/-- The first presentation of Example 6.6 imposes no residual equations
on either of its normalized affine line charts. -/
theorem lineChartLawIdeal_eq_bot (k : Type u) [CommRing k]
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1)) :
    chartLawIdeal (fun _ => 1) I (lineLaws k) = ⊥ := by
  apply le_antisymm _ bot_le
  rw [chartLawIdeal_le_iff]
  rintro (⟨l, i, j⟩ | ⟨l, j, m⟩) <;> exact nomatch l

/-- The coefficient ring of either empty-Law chart is its original
polynomial ambient ring, via the canonical quotient comparison. -/
def lineChartRingEquivAmbient (k : Type u) [CommRing k]
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1)) :
    ChartRing (fun _ => 1) I (lineLaws k) ≃ₐ[k] ChartAmbient k I :=
  (Ideal.quotientEquivAlgOfEq k (lineChartLawIdeal_eq_bot k I)).trans
    (AlgEquiv.quotientBot k (ChartAmbient k I))

/-- The empty-Law quotient comparison retains each original polynomial coefficient. -/
private theorem lineChartRingEquivAmbient_quotient (k : Type u) [CommRing k]
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1))
    (p : ChartAmbient k I) :
    lineChartRingEquivAmbient k I (chartQuotient (fun _ => 1) I (lineLaws k) p) = p := by
  simp [lineChartRingEquivAmbient, chartQuotient, Ideal.quotientEquivAlgOfEq_mk]

/-- The unique unselected column in a two-generator rank-one chart. -/
private def lineOtherColumn
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1)) : Fin 2 :=
  ⟨1 - (I PUnit.unit 0).val, by have := (I PUnit.unit 0).isLt; omega⟩

/-- Complementing the selected binary index produces an unselected column. -/
private theorem lineOtherColumn_not_selected
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1)) :
    lineOtherColumn I ∉ Set.range (I PUnit.unit) := by
  rintro ⟨a, ha⟩
  have a_zero : a = 0 := Subsingleton.elim _ _
  rw [a_zero] at ha
  have h := congrArg Fin.val ha
  have := (I PUnit.unit 0).isLt
  dsimp only [lineOtherColumn] at h
  omega

/-- An empty primitive signature leaves only the single unselected marking entry. -/
private def lineChartVariableUnique
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1)) :
    Unique (ChartVariable I) where
  default := .inl ⟨PUnit.unit, 0, lineOtherColumn I, lineOtherColumn_not_selected I⟩
  uniq z := by
    rcases z with (⟨s, a, ⟨j, hj⟩⟩ | ⟨e, b, x⟩)
    · cases s
      have a_zero : a = 0 := Subsingleton.elim _ _
      subst a
      have j_ne : j.val ≠ (I PUnit.unit 0).val := by
        intro h
        exact hj ⟨0, Fin.ext h.symm⟩
      have j_eq : j = lineOtherColumn I := by
        apply Fin.ext
        have hj_lt : j.val < 2 := j.isLt
        have he_lt : (I PUnit.unit 0).val < 2 := (I PUnit.unit 0).isLt
        change j.val = 1 - (I PUnit.unit 0).val
        omega
      subst j
      rfl
    · rcases e with (e | e) <;> exact nomatch e

/-- The two normalized empty-Law charts of Example 6.6 each have exactly
one independent marking coefficient, hence the usual affine-line ring. -/
def lineChartRingEquivPolynomial (k : Type u) [CommRing k]
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1)) :
    ChartRing (fun _ => 1) I (lineLaws k) ≃ₐ[k] Polynomial k := by
  letI := lineChartVariableUnique I
  let e : ChartVariable I ≃ PUnit.{1} := Equiv.equivPUnit _
  exact (lineChartRingEquivAmbient k I).trans
    ((MvPolynomial.renameEquiv k e).trans
      (MvPolynomial.pUnitAlgEquiv k))

/-- The ordinary affine coordinate reads precisely the normalized marking entry. -/
private theorem lineChartRingEquivPolynomial_marking (k : Type u) [CommRing k]
    (I : ChartIndex (sig := lineSignature.{u}) (fun _ => 2) (fun _ => 1)) (j : Fin 2) :
    lineChartRingEquivPolynomial k I
      (chartQuotient (fun _ => 1) I (lineLaws k) (markingEntry k I PUnit.unit 0 j)) =
      if j = I PUnit.unit 0 then 1 else Polynomial.X := by
  classical
  by_cases h : j = I PUnit.unit 0
  · subst j
    rw [markingEntry_selected]
    simp
  · have outside : j ∉ Set.range (I PUnit.unit) := by
      rintro ⟨a, ha⟩
      have a_zero : a = 0 := Subsingleton.elim _ _
      exact h (ha.symm.trans (congrArg (I PUnit.unit) a_zero))
    rw [markingEntry_unselected _ _ _ _ _ outside, if_neg h]
    simp [lineChartRingEquivPolynomial, lineChartRingEquivAmbient_quotient,
      MvPolynomial.renameEquiv_apply, MvPolynomial.pUnitAlgEquiv_apply]

namespace RankOneChartGeometry

variable {sig : Signature.{u}} [Unique sig.SortType]

/-- Compare the genuine homogeneous coordinate ring with the original
normalized marking chart, in the same selected-column order. -/
private def lineProjRingEquivChart (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X (I default 0)) ≃+* ChartRing (fun _ => 1) I Q :=
  (lineProjStandardRingEquivPolynomial k (I default 0)).trans
    (E I).symm.toRingEquiv

/-- The comparison retains every normalized marking ratio, including the selected unit column. -/
private theorem lineProjRingEquivChart_ratio (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2) :
    lineProjRingEquivChart k Q E I (lineHomogeneousRatio k (I default 0) j) =
      chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j) := by
  apply (E I).injective
  simp only [lineProjRingEquivChart, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe,
    AlgEquiv.coe_ringEquiv, AlgEquiv.apply_symm_apply]
  rw [lineProjStandardRingEquivPolynomial_ratio, hE]

/-- The homogeneous-to-marking comparison retains the original ground coefficients. -/
private theorem lineProjRingEquivChart_coeff (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (r : k) :
    lineProjRingEquivChart k Q E I (lineHomogeneousCoeff k (I default 0) r) =
      algebraMap k _ r := by
  apply (E I).injective
  simp only [lineProjRingEquivChart, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe,
    AlgEquiv.coe_ringEquiv, AlgEquiv.apply_symm_apply]
  rw [lineProjStandardRingEquivPolynomial_coeff, AlgEquiv.commutes]
  rfl

/-- With one rank-one sort, the actual overlap determinant is exactly
the candidate normalized marking coefficient. -/
private theorem lineOverlapDet (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    overlapDet Q (fun _ => 2) (fun _ => 1) I J =
      chartQuotient (fun _ => 1) I Q
        (markingEntry k I default 0 (J default 0)) := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  dsimp only [overlapDet]
  calc
    _ = (changeMatrix Q (fun _ => 2) (fun _ => 1) I J default).det :=
      Fintype.prod_subsingleton (ι := sig.SortType) _ default
    _ = _ := Matrix.det_eq_elem_of_subsingleton _ 0

/-- The original quotient transition rescales the whole rank-one marking
row by the invertible candidate column, retaining every generator label. -/
private theorem lineTransition_marking_mul (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (l : Fin 2) :
    chartTransitionRing Q (fun _ => 2) (fun _ => 1) I J
        (algebraMap _ _ (chartMarkingMatrix Q (fun _ => 2) (fun _ => 1) J
          default 0 l)) *
      algebraMap _ _ (overlapDet Q (fun _ => 2) (fun _ => 1) I J) =
      algebraMap _ _ (chartMarkingMatrix Q (fun _ => 2) (fun _ => 1) I
        default 0 l) := by
  let A := localizedChartChangeMatrix Q (fun _ => 2) (fun _ => 1) I J default
  have hA : A 0 0 = algebraMap _ _
      (overlapDet Q (fun _ => 2) (fun _ => 1) I J) := by
    change algebraMap _ (Localization.Away (overlapDet Q (fun _ => 2) (fun _ => 1) I J))
      (chartQuotient (fun _ => 1) I Q
        (markingEntry k I default 0 (J default 0))) = _
    exact congrArg (algebraMap _ (Localization.Away (overlapDet Q (fun _ => 2) (fun _ => 1) I J)))
      (lineOverlapDet k Q I J).symm
  have det : A.det = algebraMap _ _
      (overlapDet Q (fun _ => 2) (fun _ => 1) I J) :=
    (Matrix.det_eq_elem_of_subsingleton A 0).trans hA
  have unit : IsUnit A.det := det.symm ▸ IsLocalization.Away.algebraMap_isUnit _
  have inverse := congrArg (fun M : Matrix (Fin 1) (Fin 1) _ => M 0 0)
    (Matrix.mul_nonsing_inv A unit)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply, ite_true] at inverse
  rw [chartTransitionRing_marking]
  simp only [Fin.sum_univ_one]
  change (A⁻¹ 0 0 * _) * _ = _
  calc
    _ = (A 0 0 * A⁻¹ 0 0) * algebraMap _ _
        (chartMarkingMatrix Q (fun _ => 2) (fun _ => 1) I default 0 l) := by
          rw [hA]
          ring
    _ = _ := by rw [inverse, one_mul]

/-- The affine chart comparison carries the genuine homogeneous ratio
powers to the actual candidate-determinant powers. -/
private theorem lineOverlapPowers (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    (Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem
      (MvPolynomial.isHomogeneous_X k (I default 0))
      (MvPolynomial.isHomogeneous_X k (J default 0)))).map
        (lineProjRingEquivChart k Q E I).toMonoidHom =
      Submonoid.powers (overlapDet Q (fun _ => 2) (fun _ => 1) I J) := by
  rw [Submonoid.map_powers]
  congr 1
  simpa only [HomogeneousLocalization.Away.isLocalizationElem, pow_one,
    lineHomogeneousRatio, (lineOverlapDet k Q)] using
      lineProjRingEquivChart_ratio k Q E hE I (J default 0)

/-- The genuine homogeneous ring of a projective intersection is the
localization of the original marking chart at its actual determinant. -/
private def lineOverlapRingEquiv (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1))
    (x : MvPolynomial (Fin 2) k)
    (hx : x = MvPolynomial.X (I default 0) * MvPolynomial.X (J default 0)) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) x ≃+*
      Localization.Away (overlapDet Q (fun _ => 2) (fun _ => 1) I J) := by
  let e := lineProjRingEquivChart k Q E I
  let f := HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k (J default 0)) hx
  letI := f.toAlgebra
  letI := HomogeneousLocalization.Away.isLocalization_mul
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k (I default 0))
    (MvPolynomial.isHomogeneous_X k (J default 0)) hx (by decide : (1 : ℕ) ≠ 0)
  exact IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (HomogeneousLocalization.Away.isLocalizationElem
      (MvPolynomial.isHomogeneous_X k (I default 0))
      (MvPolynomial.isHomogeneous_X k (J default 0))))
    (T := Submonoid.powers (overlapDet Q (fun _ => 2) (fun _ => 1) I J))
    (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) x)
    (Localization.Away (overlapDet Q (fun _ => 2) (fun _ => 1) I J)) e (lineOverlapPowers k Q E hE I J)

/-- The projective-intersection comparison extends the selected-chart ring comparison. -/
private theorem lineOverlapRingEquiv_awayMap (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1))
    (x : MvPolynomial (Fin 2) k)
    (hx : x = MvPolynomial.X (I default 0) * MvPolynomial.X (J default 0))
    (a : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X (I default 0))) :
    lineOverlapRingEquiv k Q E hE I J x hx
      (HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k (J default 0)) hx a) =
      algebraMap _ _ (lineProjRingEquivChart k Q E I a) := by
  let f := HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k (J default 0)) hx
  letI := f.toAlgebra
  letI := HomogeneousLocalization.Away.isLocalization_mul
    (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k (I default 0))
    (MvPolynomial.isHomogeneous_X k (J default 0)) hx (by decide : (1 : ℕ) ≠ 0)
  change IsLocalization.ringEquivOfRingEquiv
    (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) x)
    (Localization.Away (overlapDet Q (fun _ => 2) (fun _ => 1) I J))
    (lineProjRingEquivChart k Q E I) (lineOverlapPowers k Q E hE I J) (algebraMap _ _ a) = _
  exact IsLocalization.ringEquivOfRingEquiv_eq (lineOverlapPowers k Q E hE I J) a

/-- The two normalized homogeneous marking rows differ by the actual
invertible selected-column ratio on their common projective open. -/
private theorem lineCommonRatio_relation (k : Type u) [CommRing k] (i j l : Fin 2) :
    HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k i)
        (mul_comm (MvPolynomial.X i) (MvPolynomial.X j)) (lineHomogeneousRatio k j l) *
      HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k j) rfl (lineHomogeneousRatio k i j) =
      HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k j) rfl (lineHomogeneousRatio k i l) := by
  apply HomogeneousLocalization.val_injective
  simp only [lineHomogeneousRatio, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.val_mul, HomogeneousLocalization.Away.val_mk, pow_one]
  rw [Localization.mk_mul]
  simp only [Localization.mk_eq_mk']
  apply IsLocalization.mk'_eq_of_eq
  simp only [Submonoid.coe_mul]
  ring

/-- The original ground coefficient has the same image from either projective chart. -/
private theorem lineCommonCoeff_eq (k : Type u) [CommRing k] (i j : Fin 2) (r : k) :
    HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k i)
        (mul_comm (MvPolynomial.X i) (MvPolynomial.X j)) (lineHomogeneousCoeff k j r) =
      HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k j) rfl (lineHomogeneousCoeff k i r) := by
  apply HomogeneousLocalization.val_injective
  simp only [lineHomogeneousCoeff, HomogeneousLocalization.awayMap_mk,
    HomogeneousLocalization.Away.val_mk, pow_zero, mul_one]

/-- On distinct standard opens, the genuine homogeneous localization
comparison gives exactly the original quotient coordinate transition. -/
private theorem lineOverlapRingEquiv_transition (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1))
    (ne : I default 0 ≠ J default 0) :
    (lineOverlapRingEquiv k Q E hE I J
      (MvPolynomial.X (I default 0) * MvPolynomial.X (J default 0)) rfl).toRingHom =
      (chartTransitionRing Q (fun _ => 2) (fun _ => 1) I J).toRingHom.comp
        (lineOverlapRingEquiv k Q E hE J I
          (MvPolynomial.X (I default 0) * MvPolynomial.X (J default 0))
          (mul_comm _ _)).toRingHom := by
  let i := I default 0
  let j := J default 0
  let x : MvPolynomial (Fin 2) k := MvPolynomial.X i * MvPolynomial.X j
  let cI := lineOverlapRingEquiv k Q E hE I J x rfl
  let cJ := lineOverlapRingEquiv k Q E hE J I x (mul_comm _ _)
  let t := chartTransitionRing Q (fun _ => 2) (fun _ => 1) I J
  let bJ := HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k i) (mul_comm (MvPolynomial.X i) (MvPolynomial.X j))
  let e := lineProjStandardRingEquivPolynomial k j
  letI := bJ.toAlgebra
  letI : IsLocalization.Away (lineHomogeneousRatio k j i)
      (HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) x) := by
    simpa only [lineHomogeneousRatio, HomogeneousLocalization.Away.isLocalizationElem, pow_one] using
      HomogeneousLocalization.Away.isLocalization_mul
        (𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.isHomogeneous_X k j) (MvPolynomial.isHomogeneous_X k i)
        (mul_comm (MvPolynomial.X i) (MvPolynomial.X j)) (by decide : (1 : ℕ) ≠ 0)
  change cI.toRingHom = t.toRingHom.comp cJ.toRingHom
  apply IsLocalization.ringHom_ext (Submonoid.powers (lineHomogeneousRatio k j i))
  change cI.toRingHom.comp bJ = (t.toRingHom.comp cJ.toRingHom).comp bJ
  have poly : (cI.toRingHom.comp bJ).comp e.symm.toRingHom =
      ((t.toRingHom.comp cJ.toRingHom).comp bJ).comp e.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro r
      have coeff : e.symm (Polynomial.C r) = lineHomogeneousCoeff k j r := by
        apply e.injective
        rw [e.apply_symm_apply, lineProjStandardRingEquivPolynomial_coeff]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, coeff]
      change cI (bJ (lineHomogeneousCoeff k j r)) = t (cJ (bJ (lineHomogeneousCoeff k j r)))
      conv_lhs => rw [lineCommonCoeff_eq]
      rw [(lineOverlapRingEquiv_awayMap k Q E hE), (lineOverlapRingEquiv_awayMap k Q E hE),
        (lineProjRingEquivChart_coeff k Q E), (lineProjRingEquivChart_coeff k Q E)]
      simp only [← IsScalarTower.algebraMap_apply k, t.commutes]
    · have coord : e.symm Polynomial.X = lineHomogeneousRatio k j i := by
        apply e.injective
        rw [e.apply_symm_apply, lineProjStandardRingEquivPolynomial_ratio, if_neg ne]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, coord]
      change cI (bJ (lineHomogeneousRatio k j i)) = t (cJ (bJ (lineHomogeneousRatio k j i)))
      have unit := IsLocalization.Away.algebraMap_isUnit
        (S := Localization.Away (overlapDet Q (fun _ => 2) (fun _ => 1) I J))
        (overlapDet Q (fun _ => 2) (fun _ => 1) I J)
      apply unit.mul_left_inj.mp
      have homogeneous := congrArg cI (lineCommonRatio_relation k i j i)
      rw [map_mul, (lineOverlapRingEquiv_awayMap k Q E hE), (lineOverlapRingEquiv_awayMap k Q E hE),
        (lineProjRingEquivChart_ratio k Q E hE), (lineProjRingEquivChart_ratio k Q E hE)] at homogeneous
      have transition := lineTransition_marking_mul k Q I J i
      rw [(lineOverlapRingEquiv_awayMap k Q E hE), (lineProjRingEquivChart_ratio k Q E hE)]
      change _ * _ = t (algebraMap _ _ (chartMarkingMatrix Q
        (fun _ => 2) (fun _ => 1) J default 0 i)) * _
      rw [transition]
      simpa only [(lineOverlapDet k Q), chartMarkingMatrix] using homogeneous
  apply RingHom.ext
  intro a
  have h := RingHom.congr_fun poly (e a)
  simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] using h

/-- The canonical map of each original normalized chart into the actual Proj. -/
private def lineChartToProj (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    chartScheme Q (fun _ => 2) (fun _ => 1) I ⟶ projectiveLine k :=
  Spec.map (lineProjRingEquivChart k Q E I).toCommRingCatIso.hom ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X (I default 0)) (MvPolynomial.isHomogeneous_X k (I default 0)) (by decide)

/-- The chart-to-Proj comparison is an actual open immersion. -/
private instance lineChartToProj_isOpenImmersion (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    IsOpenImmersion (lineChartToProj k Q E I) := by
  unfold lineChartToProj
  infer_instance

/-- The comparison identifies the specified determinant overlap with the
preimage of the other genuine standard projective open. -/
private theorem lineChartToProj_preimage (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    lineChartToProj k Q E I ⁻¹ᵁ lineProjOpen k (J default 0) =
      overlapOpen Q (fun _ => 2) (fun _ => 1) I J := by
  rw [lineChartToProj, Scheme.Hom.comp_preimage]
  rw [show lineProjOpen k (J default 0) =
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X (J default 0)) from rfl]
  rw [Proj.awayι_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (lineProjRingEquivChart k Q E I
    (HomogeneousLocalization.Away.isLocalizationElem
      (MvPolynomial.isHomogeneous_X k (I default 0))
      (MvPolynomial.isHomogeneous_X k (J default 0)))) = _
  simp only [HomogeneousLocalization.Away.isLocalizationElem, pow_one]
  change PrimeSpectrum.basicOpen (lineProjRingEquivChart k Q E I
    (lineHomogeneousRatio k (I default 0) (J default 0))) = _
  rw [(lineProjRingEquivChart_ratio k Q E hE)]
  change PrimeSpectrum.basicOpen _ = PrimeSpectrum.basicOpen _
  rw [(lineOverlapDet k Q)]
  all_goals decide

/-- On an actual determinant overlap, the chart-to-Proj map is induced
from the genuine common homogeneous localization. -/
private theorem lineChartToProj_overlap (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1))
    (x : MvPolynomial (Fin 2) k)
    (hx : x = MvPolynomial.X (I default 0) * MvPolynomial.X (J default 0)) :
    (overlapOpen Q (fun _ => 2) (fun _ => 1) I J).ι ≫ lineChartToProj k Q E I =
      (chartOverlapSpecIso Q (fun _ => 2) (fun _ => 1) I J).hom ≫
        Spec.map (lineOverlapRingEquiv k Q E hE I J x hx).toCommRingCatIso.hom ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) k) x
            (hx ▸ SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X k (I default 0))
              (MvPolynomial.isHomogeneous_X k (J default 0))) (by decide) := by
  let f := HomogeneousLocalization.awayMap (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k (J default 0)) hx
  have ringMap : (lineProjRingEquivChart k Q E I).toCommRingCatIso.hom ≫
        CommRingCat.ofHom (algebraMap _
          (Localization.Away (overlapDet Q (fun _ => 2) (fun _ => 1) I J))) =
      CommRingCat.ofHom f ≫ (lineOverlapRingEquiv k Q E hE I J x hx).toCommRingCatIso.hom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (lineOverlapRingEquiv_awayMap k Q E hE I J x hx a).symm
  rw [lineChartToProj, ← chartOverlapSpecIso_ι]
  simp only [Category.assoc]
  rw [← Category.assoc _ (Spec.map (lineProjRingEquivChart k Q E I).toCommRingCatIso.hom) _,
    ← Spec.map_comp, ringMap, Spec.map_comp]
  rw [Category.assoc, Proj.SpecMap_awayMap_awayι]

/-- A rank-one two-generator chart is determined by its sole selected column. -/
private theorem lineChartIndex_ext
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1))
    (h : I default 0 = J default 0) : I = J := by
  funext s
  have hs : s = default := Subsingleton.elim _ _
  subst s
  apply DFunLike.ext
  intro a
  have az : a = 0 := Subsingleton.elim _ _
  simpa only [az] using h

/-- The original marked transition maps agree with the genuine Proj
identifications on every determinant overlap. -/
private theorem lineChartToProj_compatible (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I J : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    (chartTransition Q (fun _ => 2) (fun _ => 1) I J).hom ≫
        (overlapOpen Q (fun _ => 2) (fun _ => 1) J I).ι ≫ lineChartToProj k Q E J =
      (overlapOpen Q (fun _ => 2) (fun _ => 1) I J).ι ≫ lineChartToProj k Q E I := by
  by_cases h : I default 0 = J default 0
  · have same := lineChartIndex_ext I J h
    subst J
    rw [chartTransition_self, Category.id_comp]
  · let x : MvPolynomial (Fin 2) k := MvPolynomial.X (I default 0) * MvPolynomial.X (J default 0)
    rw [lineChartToProj_overlap k Q E hE J I x (mul_comm _ _), lineChartToProj_overlap k Q E hE I J x rfl]
    rw [← Category.assoc, ← chartTransition_spec, Category.assoc]
    rw [← Category.assoc _ (Spec.map (lineOverlapRingEquiv k Q E hE J I x (mul_comm _ _)).toCommRingCatIso.hom) _,
      ← Spec.map_comp]
    congr 2
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact (lineOverlapRingEquiv_transition k Q E hE I J h).symm

/-- Either original generator can be selected as the singleton carrier basis. -/
private def lineChartIndex (i : Fin 2) :
    ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1) :=
  fun _ => OrderEmbedding.ofStrictMono (fun _ => i) (by
    intro a b h
    have same : a = b := Subsingleton.elim _ _
    exact ((lt_irrefl b) (same ▸ h)).elim)

/-- Each original normalized chart has precisely its indicated standard projective image. -/
private theorem lineChartToProj_opensRange (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    (lineChartToProj k Q E I).opensRange = lineProjOpen k (I default 0) := by
  unfold lineChartToProj
  rw [Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]
  rfl

/-- The original chart maps descend through the specified marked gluing datum. -/
private def markedLineToProj (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X) :
    markedScheme Q (fun _ => 2) (fun _ => 1) ⟶ projectiveLine k := by
  refine Multicoequalizer.desc
    (markedGlueData Q (fun _ => 2) (fun _ => 1)).toGlueData.diagram _
    (lineChartToProj k Q E) ?_
  rintro ⟨I, J⟩
  simpa only [Category.assoc] using (lineChartToProj_compatible k Q E hE I J).symm

/-- Descent retains the explicitly constructed original affine chart maps. -/
private theorem chartInclusion_markedLineToProj (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X)
    (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) :
    chartInclusion Q (fun _ => 2) (fun _ => 1) I ≫ markedLineToProj k Q E hE =
      lineChartToProj k Q E I :=
  Multicoequalizer.π_desc _ _ _ _ _

/-- The actual determinant overlaps identify exactly the points identified by Proj. -/
private theorem markedLineToProj_injective (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X) :
    Function.Injective (markedLineToProj k Q E hE) := by
  intro a b hab
  obtain ⟨I, x, rfl⟩ := (markedGlueData Q (fun _ => 2) (fun _ => 1)).ι_jointly_surjective a
  obtain ⟨J, y, rfl⟩ := (markedGlueData Q (fun _ => 2) (fun _ => 1)).ι_jointly_surjective b
  have hxy : lineChartToProj k Q E I x = lineChartToProj k Q E J y := by
    change ((chartInclusion Q (fun _ => 2) (fun _ => 1) I) ≫ markedLineToProj k Q E hE) x =
      ((chartInclusion Q (fun _ => 2) (fun _ => 1) J) ≫ markedLineToProj k Q E hE) y at hab
    simpa only [(chartInclusion_markedLineToProj k Q E hE)] using hab
  have hx : x ∈ overlapOpen Q (fun _ => 2) (fun _ => 1) I J := by
    rw [← (lineChartToProj_preimage k Q E hE)]
    change lineChartToProj k Q E I x ∈ lineProjOpen k (J default 0)
    rw [hxy, ← (lineChartToProj_opensRange k Q E)]
    exact ⟨y, rfl⟩
  let z : chartOverlap Q (fun _ => 2) (fun _ => 1) I J := ⟨x, hx⟩
  have hy : (overlapOpen Q (fun _ => 2) (fun _ => 1) J I).ι
      ((chartTransition Q (fun _ => 2) (fun _ => 1) I J).hom z) = y := by
    apply (lineChartToProj k Q E J).isOpenEmbedding.injective
    change ((chartTransition Q (fun _ => 2) (fun _ => 1) I J).hom ≫
      (overlapOpen Q (fun _ => 2) (fun _ => 1) J I).ι ≫ lineChartToProj k Q E J) z = _
    rw [(lineChartToProj_compatible k Q E hE)]
    exact hxy
  have h := congrArg (fun f : chartOverlap Q (fun _ => 2) (fun _ => 1) I J ⟶
      markedScheme Q (fun _ => 2) (fun _ => 1) => f z)
    ((markedGlueData Q (fun _ => 2) (fun _ => 1)).glue_condition I J)
  change chartInclusion Q (fun _ => 2) (fun _ => 1) J
    ((overlapOpen Q (fun _ => 2) (fun _ => 1) J I).ι
      ((chartTransition Q (fun _ => 2) (fun _ => 1) I J).hom z)) =
    chartInclusion Q (fun _ => 2) (fun _ => 1) I x at h
  rw [hy] at h
  exact h.symm

/-- The two original normalized charts cover the genuine projective spectrum. -/
private theorem markedLineToProj_surjective (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X) :
    Function.Surjective (markedLineToProj k Q E hE) := by
  intro y
  have mem : y ∈ ⨆ i : Fin 2, lineProjOpen k i := by rw [lineProjOpen_cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp mem
  have image : y ∈ (lineChartToProj k Q E (lineChartIndex i)).opensRange := by
    rw [(lineChartToProj_opensRange k Q E)]
    exact hi
  obtain ⟨x, hx⟩ := image
  refine ⟨chartInclusion Q (fun _ => 2) (fun _ => 1) (lineChartIndex i) x, ?_⟩
  rw [← Scheme.Hom.comp_apply, (chartInclusion_markedLineToProj k Q E hE)]
  exact hx

/-- A verified polynomial presentation of every normalized rank-one chart
identifies its actual determinant gluing with the genuine projective line. -/
private def rankOneSchemeIsoProj (k : Type u) [CommRing k]
    (Q : AffineLawPresentation k sig)
    (E : ∀ I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1),
      ChartRing (fun _ => 1) I Q ≃ₐ[k] Polynomial k)
    (hE : ∀ (I : ChartIndex (sig := sig) (fun _ => 2) (fun _ => 1)) (j : Fin 2),
      E I (chartQuotient (fun _ => 1) I Q (markingEntry k I default 0 j)) =
        if j = I default 0 then 1 else Polynomial.X) :
    markedScheme Q (fun _ => 2) (fun _ => 1) ≅ projectiveLine k := by
  haveI : IsOpenImmersion (markedLineToProj k Q E hE) :=
    IsOpenImmersion.of_openCover_source (markedLineToProj k Q E hE)
      (markedGlueData Q (fun _ => 2) (fun _ => 1)).openCover
      (markedLineToProj_injective k Q E hE) (fun I => by
        change IsOpenImmersion (chartInclusion Q (fun _ => 2) (fun _ => 1) I ≫ markedLineToProj k Q E hE)
        rw [(chartInclusion_markedLineToProj k Q E hE)]
        infer_instance)
  haveI : Epi (markedLineToProj k Q E hE).base :=
    (TopCat.epi_iff_surjective _).mpr (markedLineToProj_surjective k Q E hE)
  haveI : IsIso (markedLineToProj k Q E hE) := IsOpenImmersion.isIso _
  exact asIso (markedLineToProj k Q E hE)

end RankOneChartGeometry

/-- Example 6.6 identifies the two-generator line quotient scheme with `ℙ¹_k`. -/
def twoGeneratorLineIso (k : Type u) [CommRing k] :
    markedScheme (lineLaws k) (fun _ => 2) (fun _ => 1) ≅ projectiveLine k :=
  RankOneChartGeometry.rankOneSchemeIsoProj k (lineLaws k)
    (lineChartRingEquivPolynomial k) (lineChartRingEquivPolynomial_marking k)

/-- The unary signature used by the second presentation in Example 6.6. -/
def zeroUnarySignature : Signature.{u} where
  SortType := PUnit.{u + 1}
  Total := PUnit
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity _ := ⟨[PUnit.unit], PUnit.unit⟩
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim
  quantityArity := PEmpty.elim

/-- The unary example still has exactly one carrier sort. -/
instance : Finite zeroUnarySignature.{u}.SortType := by
  change Finite PUnit.{u + 1}
  infer_instance

/-- The original unary equation is the actual tensor equation `N=0`. -/
def zeroUnaryLaws (k : Type u) [CommRing k] : AffineLawPresentation k zeroUnarySignature.{u} where
  tensorIndex := PUnit
  tensorLaw _ := ⟨.arguments [PUnit.unit], .sort PUnit.unit, .total PUnit.unit,
    .zero _ _⟩
  polynomialIndex := PEmpty
  inputs := PEmpty.elim
  output := PEmpty.elim
  polynomialLaw i := nomatch i

/-- The unary example has the same canonical singleton sort. -/
instance : Unique zeroUnarySignature.{u}.SortType := by
  change Unique PUnit.{u + 1}
  infer_instance

/-- The single unselected marking coordinate in the unary presentation. -/
private def zeroUnaryMarkVariable
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    ChartVariable I :=
  Sum.inl ⟨PUnit.unit, 0, lineOtherColumn I, lineOtherColumn_not_selected I⟩

/-- Polynomial specialization keeps the marking parameter and sets every unary coefficient to zero. -/
private def zeroUnaryAssignment (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    ChartVariable I → Polynomial k
  | .inl _ => Polynomial.X
  | .inr _ => 0

/-- Zero primitive coefficients give the actual zero unary multilinear map. -/
private theorem zeroUnaryOperation_zero (R : Type u) [CommRing R] :
    operationOfCoefficients (sig := zeroUnarySignature.{u}) (fun _ => 1) R
      (zeroUnarySignature.totalArity PUnit.unit) (fun _ _ => 0) = 0 := by
  unfold operationOfCoefficients
  have coefficients : Finsupp.equivFunOnFinite.symm
      (fun _ : (∀ i : TensorPosition (zeroUnarySignature.totalArity PUnit.unit).inputs,
        Fin 1) × Fin 1 => (0 : R)) = 0 := by
    ext z
    rfl
  rw [coefficients, map_zero]

/-- The declared polynomial specialization satisfies the original tensor equation `N=0`. -/
private theorem zeroUnaryAssignment_satisfies (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    (dataOfAssignment k I (zeroUnaryAssignment k I)).Satisfies (zeroUnaryLaws k)
      (algebraMap k (Polynomial k)) := by
  constructor
  · intro l
    change PiTensorProduct.lift
      (operationOfCoefficients (sig := zeroUnarySignature.{u}) (fun _ => 1) (Polynomial k)
        (zeroUnarySignature.totalArity PUnit.unit) (fun _ _ => 0)) = 0
    rw [zeroUnaryOperation_zero]
    exact map_zero _
  · intro l
    exact nomatch l

/-- Specialization of the actual Law quotient gives the ordinary polynomial chart ring. -/
private def zeroUnaryChartToPolynomial (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    ChartRing (fun _ => 1) I (zeroUnaryLaws k) →ₐ[k] Polynomial k :=
  Ideal.Quotient.liftₐ (chartLawIdeal (fun _ => 1) I (zeroUnaryLaws k))
    (MvPolynomial.aeval (zeroUnaryAssignment k I))
    ((dataOfAssignment_satisfies_iff k I (zeroUnaryLaws k) _).mp
      (zeroUnaryAssignment_satisfies k I))

/-- Quotient specialization reads the actual marking and primitive variable assignments. -/
private theorem zeroUnaryChartToPolynomial_generator (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1))
    (z : ChartVariable I) :
    zeroUnaryChartToPolynomial k I (chartGenerator (fun _ => 1) I (zeroUnaryLaws k) z) =
      zeroUnaryAssignment k I z := by
  change MvPolynomial.aeval (zeroUnaryAssignment k I) (MvPolynomial.X z) = _
  exact MvPolynomial.aeval_X _ _

/-- The original tensor Law kills every actual unary-operation coefficient in the quotient. -/
private theorem zeroUnaryChartGenerator_operation (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1))
    (z : OperationCoordinate zeroUnarySignature.{u} (fun _ => 1)) :
    chartGenerator (fun _ => 1) I (zeroUnaryLaws k) (Sum.inr z) = 0 := by
  let B := ChartRing (fun _ => 1) I (zeroUnaryLaws k)
  let D := realizationOfChartHom k I (zeroUnaryLaws k) (AlgHom.id k B)
  have law := D.property.2.1 PUnit.unit
  change PiTensorProduct.lift
    (operationOfCoefficients (sig := zeroUnarySignature.{u}) (fun _ => 1) B
      (zeroUnarySignature.totalArity PUnit.unit)
      (fun b a => chartGenerator (fun _ => 1) I (zeroUnaryLaws k)
        (Sum.inr ⟨Sum.inl PUnit.unit, b, a⟩))) = 0 at law
  obtain ⟨e, b, a⟩ := z
  cases e with
  | inr e => exact nomatch e
  | inl e =>
    cases e
    have value := LinearMap.congr_fun law
      (PiTensorProduct.tprod B (fun i => freeBasis (fun _ => 1) B i.1 (a i)))
    rw [PiTensorProduct.lift.tprod] at value
    have coefficient := congrFun value b
    change operationOfCoefficients (fun _ => 1) B _ _
      (fun i => freeBasis (fun _ => 1) B i.1 (a i)) b = 0 at coefficient
    rw [operationOfCoefficients_basis] at coefficient
    exact coefficient

/-- Every unary marking coordinate is the original unselected normalized column. -/
private theorem zeroUnaryMarkingCoordinate_eq
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1))
    (z : MarkingCoordinate I) :
    (Sum.inl z : ChartVariable I) = zeroUnaryMarkVariable I := by
  have unique := (lineChartVariableUnique I).uniq
    (Sum.inl z : ChartVariable (sig := lineSignature.{u}) I)
  exact congrArg Sum.inl (Sum.inl.inj unique)

/-- Evaluate the affine polynomial parameter at the actual marking generator in the Law quotient. -/
private def polynomialToZeroUnaryChart (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    Polynomial k →ₐ[k] ChartRing (fun _ => 1) I (zeroUnaryLaws k) :=
  Polynomial.aeval (chartGenerator (fun _ => 1) I (zeroUnaryLaws k) (zeroUnaryMarkVariable I))

/-- The forward and reverse polynomial maps retain the unique marking parameter. -/
private theorem zeroUnaryChart_left_inverse (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    (zeroUnaryChartToPolynomial k I).comp (polynomialToZeroUnaryChart k I) = AlgHom.id _ _ := by
  apply Polynomial.algHom_ext
  simp only [AlgHom.comp_apply, polynomialToZeroUnaryChart, Polynomial.aeval_X, AlgHom.id_apply]
  rw [zeroUnaryChartToPolynomial_generator]
  rfl

/-- The tensor equation removes the unary coefficient, so the reverse map recovers every quotient variable. -/
private theorem zeroUnaryChart_right_inverse (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    (polynomialToZeroUnaryChart k I).comp (zeroUnaryChartToPolynomial k I) = AlgHom.id _ _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro z
  change polynomialToZeroUnaryChart k I
    (zeroUnaryChartToPolynomial k I (chartGenerator (fun _ => 1) I (zeroUnaryLaws k) z)) =
      chartGenerator (fun _ => 1) I (zeroUnaryLaws k) z
  rw [zeroUnaryChartToPolynomial_generator]
  cases z with
  | inl z =>
    change Polynomial.aeval _ Polynomial.X = _
    rw [Polynomial.aeval_X]
    exact congrArg (chartGenerator (fun _ => 1) I (zeroUnaryLaws k))
      (zeroUnaryMarkingCoordinate_eq I z).symm
  | inr z =>
    change polynomialToZeroUnaryChart k I 0 = _
    rw [map_zero, zeroUnaryChartGenerator_operation]

/-- The unary-zero presentation has the original affine polynomial charts, after imposing its actual Law. -/
private def zeroUnaryChartRingEquivPolynomial (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) :
    ChartRing (fun _ => 1) I (zeroUnaryLaws k) ≃ₐ[k] Polynomial k :=
  AlgEquiv.ofAlgHom (zeroUnaryChartToPolynomial k I) (polynomialToZeroUnaryChart k I)
    (zeroUnaryChart_left_inverse k I) (zeroUnaryChart_right_inverse k I)

/-- The unary-zero polynomial chart comparison preserves every original normalized marking entry. -/
private theorem zeroUnaryChartRingEquivPolynomial_marking (k : Type u) [CommRing k]
    (I : ChartIndex (sig := zeroUnarySignature.{u}) (fun _ => 2) (fun _ => 1)) (j : Fin 2) :
    zeroUnaryChartRingEquivPolynomial k I
      (chartQuotient (fun _ => 1) I (zeroUnaryLaws k) (markingEntry k I PUnit.unit 0 j)) =
      if j = I PUnit.unit 0 then 1 else Polynomial.X := by
  classical
  by_cases h : j = I PUnit.unit 0
  · subst j
    rw [markingEntry_selected]
    simp
  · have outside : j ∉ Set.range (I PUnit.unit) := by
      rintro ⟨a, ha⟩
      have az : a = 0 := Subsingleton.elim _ _
      exact h (ha.symm.trans (congrArg (I PUnit.unit) az))
    rw [markingEntry_unselected _ _ _ _ _ outside, if_neg h]
    change zeroUnaryChartToPolynomial k I
      (chartGenerator (fun _ => 1) I (zeroUnaryLaws k) _) = _
    rw [zeroUnaryChartToPolynomial_generator]
    rfl

/-- Imposing the declared unary operation `N=0` gives the same projective line. -/
def zeroUnaryTwoGeneratorLineIso (k : Type u) [CommRing k] :
    markedScheme (zeroUnaryLaws k) (fun _ => 2) (fun _ => 1) ≅ projectiveLine k := by
  exact RankOneChartGeometry.rankOneSchemeIsoProj k (zeroUnaryLaws k)
    (zeroUnaryChartRingEquivPolynomial k) (zeroUnaryChartRingEquivPolynomial_marking k)

/-- The actual linear map with generating vector `(2,3)` in Example 6.6. -/
def twoThreeMarking : (Fin 2 → ℤ) →ₗ[ℤ] ℤ :=
  (2 : ℤ) • LinearMap.proj 0 + (3 : ℤ) • LinearMap.proj 1

/-- The named pair is onto although neither entry is a global basis. -/
theorem twoThreeMarking_surjective : Function.Surjective twoThreeMarking := by
  intro z
  refine ⟨![(-z), z], ?_⟩
  change (2 : ℤ) * (-z) + (3 : ℤ) * z = z
  ring

/-- Neither individual generator is a unit over the original integer base. -/
theorem twoThreeMarking_no_global_single_basis : ¬ IsUnit (2 : ℤ) ∧ ¬ IsUnit (3 : ℤ) := by
  norm_num [Int.isUnit_iff]

/-- The two local-basis domains cover the whole coefficient spectrum. -/
theorem twoThreeMarking_open_cover :
    PrimeSpectrum.basicOpen (2 : ℤ) ⊔ PrimeSpectrum.basicOpen (3 : ℤ) = ⊤ := by
  apply top_unique
  intro p _
  change (2 : ℤ) ∉ p.asIdeal ∨ (3 : ℤ) ∉ p.asIdeal
  by_contra h
  push_neg at h
  have one : (1 : ℤ) ∈ p.asIdeal := by
    convert p.asIdeal.sub_mem h.2 h.1 using 1
  exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem one isUnit_one)

/-- The coordinate `3/2` on the first local basis chart. -/
def threeOverTwo : Localization.Away (2 : ℤ) :=
  algebraMap ℤ _ 3 * IsLocalization.Away.invSelf (2 : ℤ)

/-- The coordinate `2/3` on the second local basis chart. -/
def twoOverThree : Localization.Away (3 : ℤ) :=
  algebraMap ℤ _ 2 * IsLocalization.Away.invSelf (3 : ℤ)

/-- On the intersection the two chart coordinates are reciprocal, so they glue. -/
theorem twoThreeMarking_overlap_reciprocal :
    ∃ (f : Localization.Away (2 : ℤ) →+* Localization.Away (6 : ℤ))
      (g : Localization.Away (3 : ℤ) →+* Localization.Away (6 : ℤ)),
      f.comp (algebraMap ℤ _) = algebraMap ℤ _ ∧
      g.comp (algebraMap ℤ _) = algebraMap ℤ _ ∧ f threeOverTwo * g twoOverThree = 1 := by
  let h₂ : IsUnit (algebraMap ℤ (Localization.Away (6 : ℤ)) 2) :=
    IsLocalization.Away.isUnit_of_dvd (6 : ℤ) (by norm_num)
  let h₃ : IsUnit (algebraMap ℤ (Localization.Away (6 : ℤ)) 3) :=
    IsLocalization.Away.isUnit_of_dvd (6 : ℤ) (by norm_num)
  let f : Localization.Away (2 : ℤ) →+* Localization.Away (6 : ℤ) :=
    IsLocalization.Away.lift (2 : ℤ) h₂
  let g : Localization.Away (3 : ℤ) →+* Localization.Away (6 : ℤ) :=
    IsLocalization.Away.lift (3 : ℤ) h₃
  refine ⟨f, g, IsLocalization.Away.lift_comp _ _,
    IsLocalization.Away.lift_comp _ _, ?_⟩
  have inv₂ : algebraMap ℤ (Localization.Away (6 : ℤ)) 2 *
      f (IsLocalization.Away.invSelf (2 : ℤ)) = 1 := by
    simpa only [map_mul, f, IsLocalization.Away.lift_eq, map_one] using
      congrArg f (IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ))
  have inv₃ : algebraMap ℤ (Localization.Away (6 : ℤ)) 3 *
      g (IsLocalization.Away.invSelf (3 : ℤ)) = 1 := by
    simpa only [map_mul, g, IsLocalization.Away.lift_eq, map_one] using
      congrArg g (IsLocalization.Away.mul_invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ))
  dsimp only [threeOverTwo, twoOverThree]
  rw [map_mul, map_mul]
  simp only [f, g, IsLocalization.Away.lift_eq]
  change (algebraMap ℤ (Localization.Away (6 : ℤ)) 3 *
      f (IsLocalization.Away.invSelf (2 : ℤ))) *
    (algebraMap ℤ (Localization.Away (6 : ℤ)) 2 *
      g (IsLocalization.Away.invSelf (3 : ℤ))) = 1
  calc
    _ = (algebraMap ℤ (Localization.Away (6 : ℤ)) 2 *
        f (IsLocalization.Away.invSelf (2 : ℤ))) *
        (algebraMap ℤ (Localization.Away (6 : ℤ)) 3 *
          g (IsLocalization.Away.invSelf (3 : ℤ))) := by ring
    _ = 1 := by rw [inv₂, inv₃, one_mul]

end Examples

end

end SHIGURE.RealizationFamilies.Marked
