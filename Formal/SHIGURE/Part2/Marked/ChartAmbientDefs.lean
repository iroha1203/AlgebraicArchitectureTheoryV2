import Formal.SHIGURE.Part2.Marked.ChartRingRepresentation
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Ambient localized coordinate changes of marked charts

Construction 6.4 changes the actual marking columns and primitive multilinear
operations before imposing the original tensor and polynomial Law ideals.

## Implementation notes

The polynomial coefficient map is read from the inverse marking matrix and
actual transported multilinear maps. Its extension inverts the reverse
candidate determinant. The localized equivalence and Law ideal calculation
retain these concrete coefficient maps.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked

open Module CategoryTheory
open scoped Matrix

noncomputable section

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

open Classical in
/-- The same determinant before imposing any Law, for the residual-ideal calculation. -/
def ambientOverlapDet (I J : ChartIndex (sig := sig) generators rank) : ChartAmbient k I :=
  letI : Fintype sig.SortType := Fintype.ofFinite _
  ∏ s, Matrix.det (fun a b => markingEntry k I s a (J s b))

/-- The candidate change-of-basis matrix over the actual ambient localization. -/
def localizedChangeMatrix (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    Matrix (Fin (rank s)) (Fin (rank s))
      (Localization.Away (ambientOverlapDet (k := k) generators rank I J)) :=
  fun a b => algebraMap _ _ (markingEntry k I s a (J s b))

/-- Each candidate basis matrix is invertible on the simultaneous determinant
open; the product ranges over the finitely many carrier sorts. -/
theorem localizedChangeMatrix_det_isUnit
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    IsUnit (localizedChangeMatrix (k := k) generators rank I J s).det := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  rw [show (localizedChangeMatrix (k := k) generators rank I J s).det =
      algebraMap _ _ (Matrix.det (fun a b => markingEntry k I s a (J s b))) from
    ((algebraMap (ChartAmbient k I)
      (Localization.Away (ambientOverlapDet (k := k) generators rank I J))).map_det _).symm]
  apply IsLocalization.Away.isUnit_of_dvd (ambientOverlapDet (k := k) generators rank I J)
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ s)

/-- Formula (6.3), before reading primitive coefficients, is an actual multilinear
map obtained by precomposing with the candidate bases and postcomposing with
the inverse output basis. -/
def ambientTransportPrimitive (I J : ChartIndex (sig := sig) generators rank)
    (e : PrimitiveSymbol sig) :
    MultilinearMap
      (Localization.Away (ambientOverlapDet (k := k) generators rank I J))
      (fun i : TensorPosition (primitiveArity e).inputs =>
        Fin (rank i.1) → Localization.Away (ambientOverlapDet (k := k) generators rank I J))
      (Fin (rank (primitiveArity e).output) →
        Localization.Away (ambientOverlapDet (k := k) generators rank I J)) :=
  (Matrix.mulVecLin (localizedChangeMatrix (k := k) generators rank I J
      (primitiveArity e).output)⁻¹).compMultilinearMap
    ((primitiveOperation _ (freeStructure rank _ (fun z =>
      algebraMap _ _ (operationEntry k I z))) e).compLinearMap
        (fun i => Matrix.mulVecLin (localizedChangeMatrix (k := k) generators rank I J i.1)))

/-- Independent coordinates after changing from the selected basis `I` to `J`.
Implementation notes: coefficients are read from the actual transported
multilinear maps; marking entries use the same inverse basis matrix. -/
def ambientCoefficientAssignment (I J : ChartIndex (sig := sig) generators rank) :
    ChartVariable J → Localization.Away (ambientOverlapDet (k := k) generators rank I J)
  | .inl ⟨s, a, j⟩ =>
    ∑ b, (localizedChangeMatrix (k := k) generators rank I J s)⁻¹ a b *
      algebraMap _ _ (markingEntry k I s b j.1)
  | .inr ⟨e, b, v⟩ =>
    ambientTransportPrimitive (k := k) generators rank I J e
      (fun i => freeBasis rank _ i.1 (v i)) b

/-- The polynomial coefficient map of the original ambient charts, prior to
extending to the reverse determinant localization. -/
def ambientCoefficientChange (I J : ChartIndex (sig := sig) generators rank) :
    ChartAmbient k J →ₐ[k]
      Localization.Away (ambientOverlapDet (k := k) generators rank I J) :=
  MvPolynomial.aeval (ambientCoefficientAssignment (k := k) generators rank I J)

/-- The coefficient map transforms all marking columns, including the selected
identity columns, by the same inverse matrix. -/
theorem ambientCoefficientChange_marking
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType)
    (a : Fin (rank s)) (j : Fin (generators s)) :
    ambientCoefficientChange (k := k) generators rank I J (markingEntry k J s a j) =
      ∑ b, (localizedChangeMatrix (k := k) generators rank I J s)⁻¹ a b *
        algebraMap _ _ (markingEntry k I s b j) := by
  classical
  by_cases selected : j ∈ Set.range (J s)
  · obtain ⟨c, rfl⟩ := selected
    rw [markingEntry_selected]
    simp only [apply_ite, map_one, map_zero]
    change (if a = c then 1 else 0) =
      ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹ *
        localizedChangeMatrix (k := k) generators rank I J s) a c
    rw [Matrix.nonsing_inv_mul _ (localizedChangeMatrix_det_isUnit generators rank I J s)]
    rfl
  · rw [markingEntry_unselected k J s a j selected]
    exact MvPolynomial.aeval_X _ _

/-- Primitive coefficients read from the transported multilinear map reconstruct
that same map, for every arity including nullary operations. -/
theorem ambientCoefficientChange_primitive
    (I J : ChartIndex (sig := sig) generators rank) (e : PrimitiveSymbol sig) :
    primitiveOperation _
      (freeStructure rank _ (fun z => ambientCoefficientChange (k := k) generators rank I J
        (operationEntry k J z))) e =
      ambientTransportPrimitive (k := k) generators rank I J e := by
  cases e with
  | inl f =>
    change operationOfCoefficients rank _ (sig.totalArity f) (fun b v =>
      MvPolynomial.aeval (ambientCoefficientAssignment (k := k) generators rank I J)
        (MvPolynomial.X (Sum.inr ⟨Sum.inl f, b, v⟩))) = _
    simp only [MvPolynomial.aeval_X]
    exact operationOfCoefficients_reconstruct rank _ _ _
  | inr q =>
    change operationOfCoefficients rank _ (sig.quantityArity q) (fun b v =>
      MvPolynomial.aeval (ambientCoefficientAssignment (k := k) generators rank I J)
        (MvPolynomial.X (Sum.inr ⟨Sum.inr q, b, v⟩))) = _
    simp only [MvPolynomial.aeval_X]
    exact operationOfCoefficients_reconstruct rank _ _ _

/-- The old selected columns become the inverse candidate basis matrix.
This is the reverse-determinant unit calculation for the localization lift. -/
theorem ambientCoefficientChange_oldColumns
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType)
    (a b : Fin (rank s)) :
    ambientCoefficientChange (k := k) generators rank I J (markingEntry k J s a (I s b)) =
      (localizedChangeMatrix (k := k) generators rank I J s)⁻¹ a b := by
  classical
  rw [ambientCoefficientChange_marking]
  simp only [markingEntry_selected, apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The reverse determinant is a unit after applying the original coefficient
change, so the polynomial map extends to the actual reverse localization. -/
theorem ambientCoefficientChange_reverseDet_isUnit
    (I J : ChartIndex (sig := sig) generators rank) :
    IsUnit (ambientCoefficientChange (k := k) generators rank I J
      (ambientOverlapDet (k := k) generators rank J I)) := by
  classical
  letI : Fintype sig.SortType := Fintype.ofFinite _
  unfold ambientOverlapDet
  rw [map_prod]
  apply IsUnit.prod_iff.mpr
  intro s _
  erw [(ambientCoefficientChange (k := k) generators rank I J).map_det]
  change IsUnit (Matrix.det (fun a b =>
    ambientCoefficientChange (k := k) generators rank I J (markingEntry k J s a (I s b))))
  simp only [ambientCoefficientChange_oldColumns]
  exact Matrix.isUnit_nonsing_inv_det_iff.mpr
    (localizedChangeMatrix_det_isUnit generators rank I J s)

/-- The explicit coefficient formula extends to a map on the reverse determinant
localization. Its inverse is established by the two successive basis changes. -/
def ambientLocalizationMap (I J : ChartIndex (sig := sig) generators rank) :
    Localization.Away (ambientOverlapDet (k := k) generators rank J I) →ₐ[k]
      Localization.Away (ambientOverlapDet (k := k) generators rank I J) := by
  let f := ambientCoefficientChange (k := k) generators rank I J
  let unit := ambientCoefficientChange_reverseDet_isUnit (k := k) generators rank I J
  refine { Localization.awayLift f.toRingHom _ unit with commutes' := ?_ }
  intro r
  change IsLocalization.Away.lift _ unit (algebraMap k _ r) = _
  rw [IsScalarTower.algebraMap_apply k (ChartAmbient k J), IsLocalization.Away.lift_eq]
  exact f.commutes r

/-- The localization map extends the independently constructed coefficient map. -/
theorem ambientLocalizationMap_algebraMap
    (I J : ChartIndex (sig := sig) generators rank) (a : ChartAmbient k J) :
    ambientLocalizationMap (k := k) generators rank I J (algebraMap _ _ a) =
      ambientCoefficientChange (k := k) generators rank I J a := by
  dsimp only [ambientLocalizationMap, AlgHom.coe_mk, RingHom.coe_mk]
  simp only [IsLocalization.Away.lift_eq]
  rfl

end

end SHIGURE.RealizationFamilies.Marked
