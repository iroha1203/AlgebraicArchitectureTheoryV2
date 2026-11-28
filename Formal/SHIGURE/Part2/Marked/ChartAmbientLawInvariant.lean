import Formal.SHIGURE.Part2.Marked.ChartAmbientDefs
import Formal.SHIGURE.Part2.Families.SchemeLawLocality

/-! # Written Law ideals under ambient basis change

Construction 6.4 carries every original tensor and universal polynomial Law
through the actual candidate basis isomorphism. Testing in the quotient by
the extended source ideal proves containment of all target residuals.
-/

namespace SHIGURE.RealizationFamilies.Marked

open Module CategoryTheory SHIGURE.TensorRealization
open scoped Matrix TensorProduct

noncomputable section

universe u

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

/-- An invertible coefficient matrix gives the actual change of free basis. -/
private def matrixBasisEquiv {A : Type u} [CommRing A] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) A) (h : IsUnit M.det) :
    (Fin n → A) ≃ₗ[A] (Fin n → A) where
  __ := Matrix.mulVecLin M
  invFun x := M⁻¹ *ᵥ x
  left_inv x := by
    change M⁻¹ *ᵥ (M *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M h, Matrix.one_mulVec]
  right_inv x := by
    change M *ᵥ (M⁻¹ *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M h, Matrix.one_mulVec]

/-- The actual candidate basis matrices intertwine every transported
primitive operation, including nullary operations and zero ranks. -/
theorem ambientCoefficientChange_preserves_primitive
    (I J : ChartIndex (sig := sig) generators rank) (e : PrimitiveSymbol sig)
    (x : ∀ i : TensorPosition (primitiveArity e).inputs,
      Fin (rank i.1) → Localization.Away (ambientOverlapDet (k := k) generators rank I J)) :
    localizedChangeMatrix (k := k) generators rank I J (primitiveArity e).output *ᵥ
      primitiveOperation _ (freeStructure rank _ (fun z =>
        ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z))) e x =
    primitiveOperation _ (freeStructure rank _ (fun z =>
      algebraMap _ _ (operationEntry k I z))) e
        (fun i => localizedChangeMatrix (k := k) generators rank I J i.1 *ᵥ x i) := by
  rw [ambientCoefficientChange_primitive]
  change localizedChangeMatrix (k := k) generators rank I J (primitiveArity e).output *ᵥ
    ((localizedChangeMatrix (k := k) generators rank I J (primitiveArity e).output)⁻¹ *ᵥ _) = _
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    (localizedChangeMatrix_det_isUnit generators rank I J _), Matrix.one_mulVec]
  rfl

/-- Formula (6.3) gives an actual isomorphism of the free primitive
structures before imposing any written Law. Its carrier maps are the
candidate basis matrices, with inverses supplied by their unit determinants. -/
def ambientCoefficientChange_structureIso
    (I J : ChartIndex (sig := sig) generators rank) :
    freeStructure rank _ (fun z =>
      ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z)) ≅
    freeStructure rank
      (Localization.Away (ambientOverlapDet (k := k) generators rank I J))
      (fun z => algebraMap _ _ (operationEntry k I z)) :=
  structureIsoOfCarrierEquiv
    { onSort := fun s => Matrix.mulVecLin (localizedChangeMatrix (k := k) generators rank I J s)
      preservesTotal := fun op x => ambientCoefficientChange_preserves_primitive
        generators rank I J (.inl op) x
      preservesQuantity := fun q x => ambientCoefficientChange_preserves_primitive
        generators rank I J (.inr q) x }
    (fun s => matrixBasisEquiv (localizedChangeMatrix (k := k) generators rank I J s)
      (localizedChangeMatrix_det_isUnit generators rank I J s)) (fun _ => rfl)

/-- Every renamed chart Law residual lies in the extended original Law
ideal. The quotient test retains all tensor Laws and all monomial
coefficients of universally interpreted polynomial Laws. -/
theorem ambientCoefficientChange_lawIdeal_le
    (I J : ChartIndex (sig := sig) generators rank) :
    Ideal.map (ambientCoefficientChange (k := k) generators rank I J).toRingHom
        (chartLawIdeal rank J P) ≤
      Ideal.map (algebraMap (ChartAmbient k I)
        (Localization.Away (ambientOverlapDet (k := k) generators rank I J)))
        (chartLawIdeal rank I P) := by
  let L := Localization.Away (ambientOverlapDet (k := k) generators rank I J)
  let K : Ideal L := Ideal.map (algebraMap (ChartAmbient k I) L) (chartLawIdeal rank I P)
  let Q := L ⧸ K
  let q : L →ₐ[k] Q := Ideal.Quotient.mkₐ k K
  let fI : ChartAmbient k I →ₐ[k] Q := q.comp (IsScalarTower.toAlgHom k (ChartAmbient k I) L)
  let fJ : ChartAmbient k J →ₐ[k] Q := q.comp (ambientCoefficientChange (k := k) generators rank I J)
  let vI : ChartVariable I → Q := fun z => fI (MvPolynomial.X z)
  let vJ : ChartVariable J → Q := fun z => fJ (MvPolynomial.X z)
  have evalI : MvPolynomial.aeval vI = fI := by ext z; exact MvPolynomial.aeval_X vI z
  have evalJ : MvPolynomial.aeval vJ = fJ := by ext z; exact MvPolynomial.aeval_X vJ z
  have sourceLaws : (dataOfAssignment k I vI).Satisfies P (algebraMap k Q) := by
    apply (dataOfAssignment_satisfies_iff k I P vI).mpr
    rw [evalI]
    intro z hz
    change Ideal.Quotient.mk K (algebraMap (ChartAmbient k I) L z) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz)
  let e : (dataOfAssignment k J vJ).realization ≅ (dataOfAssignment k I vI).realization :=
    (freeStructureBaseChangeIso (A := L) (R := Q) rank
      (fun z => ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z))).symm ≪≫
      (extendStructureFunctor L Q sig).mapIso
        (ambientCoefficientChange_structureIso generators rank I J) ≪≫
      freeStructureBaseChangeIso (A := L) (R := Q) rank
        (fun z => algebraMap (ChartAmbient k I) L (operationEntry k I z))
  have targetLaws : (dataOfAssignment k J vJ).Satisfies P (algebraMap k Q) := by
    refine ⟨fun l => ?_, fun l => ?_⟩
    · exact (TensorLaw.holds_iff_of_iso ((P.tensorLaw l).mapScalars (algebraMap k Q)) e).mpr
        (sourceLaws.1 l)
    · exact ((P.polynomialLaw l).holds_iff_of_iso (algebraMap k Q) e).mpr (sourceLaws.2 l)
  have vanishes := (dataOfAssignment_satisfies_iff k J P vJ).mp targetLaws
  rw [evalJ] at vanishes
  apply Ideal.map_le_iff_le_comap.mpr
  intro z hz
  change ambientCoefficientChange (k := k) generators rank I J z ∈ K
  have hzero : Ideal.Quotient.mk K
      (ambientCoefficientChange (k := k) generators rank I J z) = 0 := vanishes hz
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

end

end SHIGURE.RealizationFamilies.Marked
