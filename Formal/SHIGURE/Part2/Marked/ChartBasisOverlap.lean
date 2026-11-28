import Formal.SHIGURE.Part2.Marked.ChartUniversalComparison
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # The actual basis locus is the determinant chart overlap

Construction 6.4 and Theorem 6.5 use the original named marking columns.
Their stalk maps are the localized original candidate matrices. Thus their
basis locus is precisely the basic open of the product determinant, and
arbitrary chart points satisfy the same factorization criterion.
-/

universe u
namespace SHIGURE.RealizationFamilies.Marked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module SchemeDescent
open scoped TensorProduct Matrix
noncomputable section

/-- In the localized original finite-free basis, the actual localized
coefficient map has the matrix obtained by localizing its original entries. -/
private theorem localized_mulVec_surjective_iff {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (p : PrimeSpectrum R) :
    Function.Surjective (LocalizedModule.map p.asIdeal.primeCompl (Matrix.mulVecLin M)) ↔
      M.det ∉ p.asIdeal := by
  classical
  let S := p.asIdeal.primeCompl
  let Rp := Localization.AtPrime p.asIdeal
  let V := Fin n → R
  let b := (Pi.basisFun R (Fin n)).ofIsLocalizedModule Rp S (LocalizedModule.mkLinearMap S V)
  let e := b.equivFun
  let g := LocalizedModule.map S (Matrix.mulVecLin M)
  let Ml := M.map (algebraMap R Rp)
  have square : e.toLinearMap.comp g = (Matrix.mulVecLin Ml).comp e.toLinearMap := by
    apply b.ext
    intro j
    ext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change b.repr (g (b j)) i = (Ml *ᵥ e (b j)) i
    have unit : g (b j) = LocalizedModule.mkLinearMap S V
        ((Matrix.mulVecLin M) ((Pi.basisFun R (Fin n)) j)) := by
      simp only [g, b, Basis.ofIsLocalizedModule_apply, LocalizedModule.mkLinearMap_apply,
        LocalizedModule.map_mk]
      rfl
    rw [unit]
    rw [(Pi.basisFun R (Fin n)).ofIsLocalizedModule_repr_apply Rp S
      (LocalizedModule.mkLinearMap S V)]
    have sourcecoord : (Pi.basisFun R (Fin n)).repr
        ((Matrix.mulVecLin M) ((Pi.basisFun R (Fin n)) j)) i = M i j := by
      calc
        _ = ((Matrix.mulVecLin M) ((Pi.basisFun R (Fin n)) j)) i :=
          Pi.basisFun_repr R (Fin n) _ i
        _ = M i j := by
          simpa only [Pi.basisFun_apply, Matrix.mulVecLin_apply, Matrix.col_apply] using
            congrFun (Matrix.mulVec_single_one M j) i
    have eb : e (b j) = Pi.single j 1 := by
      ext z
      simp only [e, Basis.equivFun_self, Pi.single_apply, eq_comm]
    calc
      _ = (algebraMap R Rp) (M i j) := congrArg (algebraMap R Rp) sourcecoord
      _ = (Ml *ᵥ e (b j)) i := by
        rw [eb]
        exact (congrFun (Matrix.mulVec_single_one Ml j) i).symm
  have onto : Function.Surjective g ↔ Function.Surjective (Matrix.mulVecLin Ml) := by
    constructor
    · intro h y
      obtain ⟨x, hx⟩ := h (e.symm y)
      refine ⟨e x, ?_⟩
      have hx' := LinearMap.congr_fun square x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx'
      exact hx'.symm.trans (by rw [hx, e.apply_symm_apply])
    · intro h y
      obtain ⟨x, hx⟩ := h (e y)
      refine ⟨e.symm x, e.injective ?_⟩
      have hx' := LinearMap.congr_fun square (e.symm x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hx'
      exact hx'.trans (by rw [e.apply_symm_apply, hx])
  rw [onto]
  change Function.Surjective Ml.mulVec ↔ _
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  change IsUnit ((algebraMap R Rp).mapMatrix M).det ↔ _
  rw [← (algebraMap R Rp).map_det M]
  exact IsLocalization.AtPrime.isUnit_to_map_iff Rp p.asIdeal M.det

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)

/-- The actual selected universal sheaf columns are the associated sheaf
of the original candidate coefficient matrix, with the canonical free source. -/
theorem chartUniversalMarked_selectedColumns
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    selectedGeneratorMap generators rank J s ≫
        (chartUniversalMarked P generators rank I).obj.marking s =
      (freeModuleSheafAffineIso (CommRingCat.of (ChartRing rank I P)) (rank s)).hom ≫
        tilde.map (ModuleCat.ofHom (Matrix.mulVecLin (changeMatrix P generators rank I J s))) := by
  classical
  let R := CommRingCat.of (ChartRing rank I P)
  let D := realizationOfChartHom k I P (AlgHom.id k (ChartRing rank I P))
  let T := tilde.functor R
  let q := Matrix.mulVecLin (chartMarkingMatrix P generators rank I s)
  have marking : D.val.marking s = q := by
    change Matrix.mulVecLin _ = Matrix.mulVecLin _
    apply congrArg Matrix.mulVecLin
    funext a j
    exact AlgHom.congr_fun (aeval_assignmentOfChartHom k I P
      (AlgHom.id k (ChartRing rank I P))) (markingEntry k I s a j)
  let selection : (Fin (rank s) → R) →ₗ[R] (Fin (generators s) → R) :=
    Fintype.linearCombination R (fun a => Pi.single (J s a) 1)
  have coefficient : q.comp selection = Matrix.mulVecLin (changeMatrix P generators rank I J s) := by
    apply (Pi.basisFun R (Fin (rank s))).ext
    intro a
    simp only [Pi.basisFun_apply, LinearMap.comp_apply]
    rw [Fintype.linearCombination_apply_single, one_smul]
    ext b
    calc
      q (Pi.single (J s a) 1) b = chartMarkingMatrix P generators rank I s b (J s a) :=
        congrFun (Matrix.mulVec_single_one (chartMarkingMatrix P generators rank I s) (J s a)) b
      _ = (Matrix.mulVecLin (changeMatrix P generators rank I J s)) (Pi.single a 1) b :=
        (congrFun (Matrix.mulVec_single_one (changeMatrix P generators rank I J s) a) b).symm
  change selectedGeneratorMap generators rank J s ≫
    ((freeModuleSheafAffineIso R (generators s)).hom ≫
      T.map (ModuleCat.ofHom (D.val.marking s))) = _
  rw [marking, ← Category.assoc]
  unfold selectedGeneratorMap
  rw [freeModuleSheafAffineIso_freeMap, Category.assoc]
  change _ ≫ (T.map _ ≫ T.map _) = _
  rw [← T.map_comp]
  congr 1
  apply congrArg T.map
  apply ModuleCat.hom_ext
  exact coefficient

/-- The actual selected universal stalk map is surjective exactly where
the original sortwise candidate determinant avoids the corresponding prime. -/
theorem chartUniversalMarked_selectedColumns_stalk_epi_iff
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType)
    (x : PrimeSpectrum (ChartRing rank I P)) :
    Epi ((Scheme.Modules.toPresheaf (chartScheme P generators rank I) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        (selectedGeneratorMap generators rank J s ≫
          (chartUniversalMarked P generators rank I).obj.marking s)) ↔
      (changeMatrix P generators rank I J s).det ∉ x.asIdeal := by
  rw [chartUniversalMarked_selectedColumns, Functor.map_comp, epi_comp_iff_of_epi]
  exact (MinimalScheme.epi_tilde_stalk_iff
    (R := CommRingCat.of (ChartRing rank I P))
    (M := ModuleCat.of (ChartRing rank I P) (Fin (rank s) → ChartRing rank I P))
    (N := ModuleCat.of (ChartRing rank I P) (Fin (rank s) → ChartRing rank I P))
    (ModuleCat.ofHom (Matrix.mulVecLin (changeMatrix P generators rank I J s))) x).trans
      (localized_mulVec_surjective_iff _ x)

variable [Finite sig.SortType]

/-- Construction 6.4: the basis locus of the actual original universal
columns is exactly the written determinant overlap open, including rank zero. -/
theorem basisColumnsOpen_chartUniversalMarked
    (I J : ChartIndex (sig := sig) generators rank) :
    basisColumnsOpen P generators rank (chartUniversalMarked P generators rank I) J =
      overlapOpen P generators rank I J := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  ext x
  change (∀ s, Epi ((Scheme.Modules.toPresheaf (chartScheme P generators rank I) ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} x).map
        (selectedGeneratorMap generators rank J s ≫
          (chartUniversalMarked P generators rank I).obj.marking s))) ↔
    overlapDet P generators rank I J ∉ (x : PrimeSpectrum (ChartRing rank I P)).asIdeal
  simp only [overlapDet, Ideal.IsPrime.prod_mem_iff, Finset.mem_univ, true_and,
    not_exists]
  exact forall_congr' (fun s => chartUniversalMarked_selectedColumns_stalk_epi_iff
    P generators rank I J s x)

/-- For every actual test scheme, the original marked universal pullback
has the new selected basis precisely when the chart point factors through
the original determinant overlap. -/
theorem chartPointObject_hasBasisColumns_iff
    (I J : ChartIndex (sig := sig) generators rank)
    (T : Scheme.{u}) (b : T ⟶ Spec (CommRingCat.of k))
    (f : Over.mk b ⟶ Over.mk (chartBase P generators rank I)) :
    hasBasisColumns P generators rank J (chartPointObject P generators rank I T b f).obj ↔
      ∃ q : T ⟶ chartOverlap P generators rank I J,
        q ≫ (overlapOpen P generators rank I J).ι = f.left := by
  have factor := basisColumnsOpen_iff P generators rank
    (chartUniversalMarked P generators rank I) J f.left
  rw [basisColumnsOpen_chartUniversalMarked] at factor
  exact factor.symm

end
end SHIGURE.RealizationFamilies.Marked
