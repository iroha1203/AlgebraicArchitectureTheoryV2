import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! # The genuine standard charts of the projective line

Example 6.6 uses the actual projective spectrum of the standard graded
polynomial ring. Its affine chart rings are compared explicitly with
ordinary polynomial rings by dehomogenization and homogeneous ratios.

## Implementation notes

The maps act on actual homogeneous fractions. The denominator-clearing
identity proves the inverse law on every homogeneous numerator and works
also for a zero coefficient ring.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked.Examples

open AlgebraicGeometry CategoryTheory

noncomputable section

/-- Homogeneity gives the denominator-clearing identity used to identify
the actual standard Proj charts with polynomial rings. -/
private theorem homogeneous_dehomogenize {R S : Type u} [CommRing R] [CommRing S]
    (c : R →+* S) (a b t : S) (hat : a * t = 1)
    (p : MvPolynomial (Fin 2) R) (n : ℕ) (hp : p.IsHomogeneous n) :
    MvPolynomial.eval₂ c ![1, b * t] p =
      MvPolynomial.eval₂ c ![a, b] p * t ^ n := by
  classical
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  conv_rhs => rw [← p.support_sum_monomial_coeff]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d hd
  have hn := hp (MvPolynomial.mem_support_iff.mp hd)
  change Finsupp.weight (fun _ : Fin 2 => (1 : ℕ)) d = n at hn
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum, Fin.sum_univ_two] at hn
  simp only [MvPolynomial.eval₂_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_pow, one_mul]
  rw [← hn]
  calc
    c (MvPolynomial.coeff d p) * (b * t) ^ d 1 =
        c (MvPolynomial.coeff d p) * (a * t) ^ d 0 * (b * t) ^ d 1 := by
          rw [hat, one_pow, mul_one]
    _ = c (MvPolynomial.coeff d p) * (a ^ d 0 * b ^ d 1) *
        t ^ (d 0 + d 1) := by rw [mul_pow, mul_pow, pow_add]; ring

attribute [local instance] MvPolynomial.gradedAlgebra


/-- The actual degree-zero ring on the first standard open of the projective line. -/
private abbrev lineProjChartRing (k : Type u) [CommRing k] :=
  HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.X 0)

/-- Dehomogenization of the original two-variable homogeneous polynomial ring. -/
private def lineDehomogenize (k : Type u) [CommRing k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

/-- The selected coordinate maps to one, so dehomogenization extends to localization. -/
private theorem lineDehomogenize_unit (k : Type u) [CommRing k] :
    lineDehomogenize k (MvPolynomial.X 0) * 1 = 1 := by
  simp [lineDehomogenize]

/-- Restrict the dehomogenization map to the genuine homogeneous localization. -/
private def lineProjChartToPolynomial (k : Type u) [CommRing k] :
    lineProjChartRing k →+* Polynomial k :=
  (Localization.awayLift (lineDehomogenize k) (MvPolynomial.X 0)
    (isUnit_iff_exists_inv.mpr ⟨1, lineDehomogenize_unit k⟩)).comp
      (algebraMap (lineProjChartRing k) (Localization.Away (MvPolynomial.X (R := k) 0)))

/-- Ground scalars lie in the degree-zero homogeneous component. -/
private def lineCoeffToZero (k : Type u) [CommRing k] :
    k →+* MvPolynomial.homogeneousSubmodule (Fin 2) k 0 where
  toFun r := ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C _ r⟩
  map_one' := Subtype.ext (MvPolynomial.C_1)
  map_mul' r s := Subtype.ext (MvPolynomial.C_mul (a := r) (a' := s))
  map_zero' := Subtype.ext (MvPolynomial.C_0)
  map_add' r s := Subtype.ext (MvPolynomial.C_add (a := r) (a' := s))

/-- The canonical ground-ring inclusion into the first homogeneous chart. -/
private def lineProjCoeff (k : Type u) [CommRing k] : k →+* lineProjChartRing k :=
  (HomogeneousLocalization.fromZeroRingHom _ _).comp (lineCoeffToZero k)

/-- The genuine homogeneous fraction `X₁/X₀`, rather than a formal coordinate symbol. -/
private def lineProjRatio (k : Type u) [CommRing k] : lineProjChartRing k :=
  HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) 1
    (MvPolynomial.X 1) (by simpa using MvPolynomial.isHomogeneous_X k (1 : Fin 2))

/-- Evaluate an ordinary polynomial at the genuine standard-chart fraction. -/
private def polynomialToLineProjChart (k : Type u) [CommRing k] :
    Polynomial k →+* lineProjChartRing k :=
  Polynomial.eval₂RingHom (lineProjCoeff k) (lineProjRatio k)


/-- Dehomogenization reads a normalized homogeneous fraction by its numerator. -/
private theorem lineProjChartToPolynomial_mk (k : Type u) [CommRing k]
    (n : ℕ) (p : MvPolynomial (Fin 2) k)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k (n • 1)) :
    lineProjChartToPolynomial k
      (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) n p hp) =
      lineDehomogenize k p := by
  change Localization.awayLift (lineDehomogenize k) (MvPolynomial.X (R := k) (0 : Fin 2))
    (isUnit_iff_exists_inv.mpr ⟨1, lineDehomogenize_unit k⟩)
      (Localization.mk p ⟨MvPolynomial.X 0 ^ n, n, rfl⟩) = _
  simpa only [one_pow, mul_one] using
    Localization.awayLift_mk (lineDehomogenize k) (MvPolynomial.X (R := k) (0 : Fin 2))
      p 1 (lineDehomogenize_unit k) n

/-- The scalar and ratio evaluations recover the ordinary polynomial generators. -/
private theorem lineProjChartToPolynomial_left_inverse (k : Type u) [CommRing k] :
    (lineProjChartToPolynomial k).comp (polynomialToLineProjChart k) = RingHom.id _ := by
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, polynomialToLineProjChart, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.id_apply]
    change Localization.awayLift (lineDehomogenize k) (MvPolynomial.X (R := k) (0 : Fin 2))
      (isUnit_iff_exists_inv.mpr ⟨1, lineDehomogenize_unit k⟩)
        (Localization.mk (MvPolynomial.C r) 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
    simp [lineDehomogenize]
  · simp only [RingHom.comp_apply, polynomialToLineProjChart, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, RingHom.id_apply]
    rw [lineProjRatio, lineProjChartToPolynomial_mk]
    simp [lineDehomogenize]


/-- The standard homogeneous fraction has its expected value in ordinary localization. -/
private theorem lineProjChart_mk_val (k : Type u) [CommRing k]
    (n : ℕ) (p : MvPolynomial (Fin 2) k)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k (n • 1)) :
    (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) n p hp).val =
      algebraMap _ (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2))) p *
        IsLocalization.Away.invSelf (MvPolynomial.X (R := k) (0 : Fin 2)) ^ n := by
  rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk',
    IsLocalization.mk'_eq_mul_mk'_one]
  congr 1
  symm
  simpa only [one_pow, IsLocalization.Away.invSelf] using
    (IsLocalization.mk'_pow
      (M := Submonoid.powers (MvPolynomial.X (R := k) (0 : Fin 2)))
      (S := Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))
      1 ⟨MvPolynomial.X 0, Submonoid.mem_powers _⟩ n).symm

/-- The coefficient inclusion agrees with the ambient polynomial coefficient inclusion. -/
private theorem lineProjCoeff_val (k : Type u) [CommRing k] (r : k) :
    (lineProjCoeff k r).val =
      algebraMap (MvPolynomial (Fin 2) k)
        (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2))) (MvPolynomial.C r) := by
  change Localization.mk (MvPolynomial.C r) 1 = _
  exact Localization.mk_one_eq_algebraMap _


/-- Evaluating a dehomogenized polynomial at the homogeneous ratio restores
the normalized homogeneous expression in ordinary localization. -/
private theorem lineProj_evaluation (k : Type u) [CommRing k] :
    (algebraMap (lineProjChartRing k)
      (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))).comp
        ((polynomialToLineProjChart k).comp (lineDehomogenize k)) =
      MvPolynomial.eval₂Hom
        ((algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))).comp MvPolynomial.C)
        ![1, algebraMap (MvPolynomial (Fin 2) k) (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))
          (MvPolynomial.X 1) * IsLocalization.Away.invSelf (MvPolynomial.X (R := k) (0 : Fin 2))] := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simpa [lineDehomogenize, polynomialToLineProjChart] using lineProjCoeff_val k r
  · intro i
    fin_cases i
    · simp [lineDehomogenize, polynomialToLineProjChart]
    · change (polynomialToLineProjChart k (lineDehomogenize k (MvPolynomial.X 1))).val = _
      rw [show lineDehomogenize k (MvPolynomial.X 1) = Polynomial.X by simp [lineDehomogenize]]
      simp only [polynomialToLineProjChart, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
      simpa only [lineProjRatio, pow_one] using
        lineProjChart_mk_val k 1 (MvPolynomial.X 1)
          (by simpa using MvPolynomial.isHomogeneous_X k (1 : Fin 2))


/-- The explicit ratio and dehomogenization maps are mutually inverse
on every element of the actual homogeneous chart ring. -/
private theorem lineProjChartToPolynomial_right_inverse (k : Type u) [CommRing k] :
    (polynomialToLineProjChart k).comp (lineProjChartToPolynomial k) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) z
  change polynomialToLineProjChart k (lineProjChartToPolynomial k _) = _
  rw [lineProjChartToPolynomial_mk]
  apply HomogeneousLocalization.val_injective
  simp only [RingHom.id_apply]
  rw [lineProjChart_mk_val]
  change ((algebraMap (lineProjChartRing k)
    (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))).comp
      ((polynomialToLineProjChart k).comp (lineDehomogenize k))) p = _
  rw [lineProj_evaluation]
  have hh := homogeneous_dehomogenize
    ((algebraMap (MvPolynomial (Fin 2) k)
      (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))).comp MvPolynomial.C)
    (algebraMap _ _ (MvPolynomial.X (R := k) (0 : Fin 2)))
    (algebraMap _ _ (MvPolynomial.X (R := k) (1 : Fin 2)))
    (IsLocalization.Away.invSelf (MvPolynomial.X (R := k) (0 : Fin 2)))
    (IsLocalization.Away.mul_invSelf _) p n (by simpa using hp)
  convert hh using 1
  congr 1
  change (algebraMap (MvPolynomial (Fin 2) k)
    (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))).toFun p =
      (MvPolynomial.eval₂Hom
        ((algebraMap (MvPolynomial (Fin 2) k)
          (Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)))).comp MvPolynomial.C)
        ![algebraMap _ _ (MvPolynomial.X (R := k) (0 : Fin 2)),
          algebraMap _ _ (MvPolynomial.X (R := k) (1 : Fin 2))]) p
  apply congrArg (fun f : MvPolynomial (Fin 2) k →+*
      Localization.Away (MvPolynomial.X (R := k) (0 : Fin 2)) => f p)
  apply MvPolynomial.ringHom_ext
  · intro r; simp
  · intro i; fin_cases i <;> simp


/-- The actual degree-zero homogeneous localization on `D₊(X₀)` is the
ordinary polynomial ring, with coordinate `X₁/X₀`. -/
private def lineProjChartRingEquivPolynomial (k : Type u) [CommRing k] :
    lineProjChartRing k ≃+* Polynomial k :=
  RingEquiv.ofRingHom (lineProjChartToPolynomial k) (polynomialToLineProjChart k)
    (lineProjChartToPolynomial_left_inverse k) (lineProjChartToPolynomial_right_inverse k)

/-- Relabeling homogeneous coordinates induces the actual corresponding
map on homogeneous localization rings. -/
private def lineHomogeneousRename (k : Type u) [CommRing k]
    (e : Equiv.Perm (Fin 2)) (i j : Fin 2) (h : e i = j) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X i) →+*
      HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X j) :=
  HomogeneousLocalization.map _ _ (MvPolynomial.rename e).toRingHom
    (by
      rintro _ ⟨n, rfl⟩
      change MvPolynomial.rename e (MvPolynomial.X (R := k) i ^ n) ∈
        Submonoid.powers (MvPolynomial.X j)
      simpa only [map_pow, MvPolynomial.rename_X, h] using
        (show MvPolynomial.X (R := k) j ^ n ∈ Submonoid.powers (MvPolynomial.X j) from ⟨n, rfl⟩))
    (fun _ _ hp => MvPolynomial.IsHomogeneous.rename_isHomogeneous hp)

/-- Relabeling acts on the numerator of a normalized homogeneous fraction. -/
private theorem lineHomogeneousRename_mk (k : Type u) [CommRing k]
    (e : Equiv.Perm (Fin 2)) (i j : Fin 2) (h : e i = j)
    (n : ℕ) (p : MvPolynomial (Fin 2) k)
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k (n • 1)) :
    lineHomogeneousRename k e i j h
      (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.isHomogeneous_X k i) n p hp) =
      HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.isHomogeneous_X k j) n
        (MvPolynomial.rename e p) (MvPolynomial.IsHomogeneous.rename_isHomogeneous hp) := by
  apply HomogeneousLocalization.val_injective
  change Localization.mk (MvPolynomial.rename e p)
      ⟨MvPolynomial.rename e (MvPolynomial.X i ^ n), _⟩ =
    Localization.mk (MvPolynomial.rename e p) ⟨MvPolynomial.X j ^ n, _⟩
  congr 1
  apply Subtype.ext
  simp only [map_pow, MvPolynomial.rename_X, h]

/-- Inverse relabelings are inverse on the genuine homogeneous fractions. -/
private theorem lineHomogeneousRename_comp (k : Type u) [CommRing k]
    (e : Equiv.Perm (Fin 2)) (i j : Fin 2) (h : e i = j) :
    (lineHomogeneousRename k e.symm j i (by rw [← h]; simp)).comp
      (lineHomogeneousRename k e i j h) = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨n, p, hp, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (MvPolynomial.isHomogeneous_X k i) z
  rw [RingHom.comp_apply, lineHomogeneousRename_mk, lineHomogeneousRename_mk,
    RingHom.id_apply]
  apply HomogeneousLocalization.val_injective
  simp only [HomogeneousLocalization.Away.val_mk, MvPolynomial.rename_rename,
    Equiv.symm_comp_self, MvPolynomial.rename_id, AlgHom.id_apply]


/-- Either selected homogeneous coordinate gives the same ordinary polynomial chart. -/
def lineProjStandardRingEquivPolynomial (k : Type u) [CommRing k] (i : Fin 2) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X i) ≃+* Polynomial k := by
  let e := Equiv.swap i (0 : Fin 2)
  have h : e i = 0 := Equiv.swap_apply_left _ _
  let a := lineHomogeneousRename k e i 0 h
  let b := lineHomogeneousRename k e.symm 0 i (by rw [← h]; simp)
  refine (RingEquiv.ofRingHom a b ?_ ?_).trans (lineProjChartRingEquivPolynomial k)
  · exact lineHomogeneousRename_comp k e.symm 0 i (by rw [← h]; simp)
  · exact lineHomogeneousRename_comp k e i 0 h


/-- The ratio of two original degree-one homogeneous coordinates on a standard open. -/
def lineHomogeneousRatio (k : Type u) [CommRing k] (i j : Fin 2) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k i) 1 (MvPolynomial.X j)
      (by simpa only [smul_eq_mul, mul_one] using MvPolynomial.isHomogeneous_X k j)

/-- The standard affine coordinate is the ratio of the unselected
homogeneous coordinate to the selected coordinate. -/
theorem lineProjStandardRingEquivPolynomial_ratio (k : Type u) [CommRing k]
    (i j : Fin 2) :
    lineProjStandardRingEquivPolynomial k i (lineHomogeneousRatio k i j) =
      if j = i then 1 else Polynomial.X := by
  classical
  let e := Equiv.swap i (0 : Fin 2)
  have h : e i = 0 := Equiv.swap_apply_left _ _
  have mapped :
      lineHomogeneousRename k e i 0 h
        (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.isHomogeneous_X k i) 1
          (MvPolynomial.X j) (by simpa using MvPolynomial.isHomogeneous_X k j)) =
      HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.isHomogeneous_X k (0 : Fin 2)) 1
        (MvPolynomial.X (e j)) (by simpa using MvPolynomial.isHomogeneous_X k (e j)) := by
    simpa only [MvPolynomial.rename_X] using
      lineHomogeneousRename_mk k e i 0 h 1 (MvPolynomial.X j)
        (by simpa using MvPolynomial.isHomogeneous_X k j)
  change lineProjChartToPolynomial k (lineHomogeneousRename k e i 0 h
    (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.isHomogeneous_X k i) 1 (MvPolynomial.X j) _)) = _
  rw [mapped, lineProjChartToPolynomial_mk]
  have coordinate : e j = if j = i then 0 else 1 := by
    exact (show ∀ i j : Fin 2, Equiv.swap i 0 j = if j = i then 0 else 1 by decide) i j
  simp only [lineDehomogenize, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, coordinate]
  split_ifs <;> rfl

/-- Ground scalars as genuine degree-zero homogeneous fractions on a standard open. -/
def lineHomogeneousCoeff (k : Type u) [CommRing k] (i : Fin 2) (r : k) :
    HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.X i) :=
  HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.isHomogeneous_X k i) 0 (MvPolynomial.C r)
      (by simpa only [zero_smul] using MvPolynomial.isHomogeneous_C (Fin 2) r)

/-- The standard-chart comparison preserves the original ground coefficients. -/
theorem lineProjStandardRingEquivPolynomial_coeff (k : Type u) [CommRing k]
    (i : Fin 2) (r : k) :
    lineProjStandardRingEquivPolynomial k i (lineHomogeneousCoeff k i r) = Polynomial.C r := by
  let e := Equiv.swap i (0 : Fin 2)
  have h : e i = 0 := Equiv.swap_apply_left _ _
  change lineProjChartToPolynomial k (lineHomogeneousRename k e i 0 h
    (HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin 2) k)
      (MvPolynomial.isHomogeneous_X k i) 0 (MvPolynomial.C r) _)) = _
  rw [lineHomogeneousRename_mk, lineProjChartToPolynomial_mk]
  simp [lineDehomogenize]


/-- The projective line is the actual Proj of the standard graded polynomial ring. -/
def projectiveLine (k : Type u) [CommRing k] : Scheme.{u} := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  exact AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin 2) k)

/-- The genuine standard opens `D₊(Xᵢ)` on the projective line of Example 6.6. -/
def lineProjOpen (k : Type u) [CommRing k] (i : Fin 2) : (projectiveLine k).Opens :=
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X i)

/-- The original standard homogeneous coordinates cover the genuine projective spectrum. -/
theorem lineProjOpen_cover (k : Type u) [CommRing k] :
    (⨆ i : Fin 2, lineProjOpen k i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro n hn p hp
  change p ∈ Ideal.span (Set.range (MvPolynomial.X (R := k) : Fin 2 → _))
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro d hd
  by_contra! h
  have hz : d = 0 := Finsupp.ext (fun i => h i (Set.mem_univ i))
  have hh := hp (MvPolynomial.mem_support_iff.mp hd)
  change Finsupp.weight (fun _ : Fin 2 => (1 : ℕ)) d = n at hh
  rw [hz, map_zero] at hh
  omega

/-- Both genuine standard opens have their explicit affine polynomial presentation. -/
def lineProjOpenIsoPolynomial (k : Type u) [CommRing k] (i : Fin 2) :
    (lineProjOpen k i).toScheme ≅ Spec (CommRingCat.of (Polynomial k)) :=
  Proj.basicOpenIsoSpec (MvPolynomial.homogeneousSubmodule (Fin 2) k)
    (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) (by decide) ≪≫
      Scheme.Spec.mapIso (lineProjStandardRingEquivPolynomial k i).symm.toCommRingCatIso.op


end

end SHIGURE.RealizationFamilies.Marked.Examples
