import Formal.SHIGURE.Part2.Marked.ChartAmbientTransition
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Specializing ambient marked chart changes

Construction 6.4 retains the actual primitive-structure isomorphism after
any ring homomorphism from an ambient overlap localization. The carrier
maps are the specialized candidate matrices and preserve every marking.

## Implementation notes

The primitive comparison is proved on finite-free input bases and then
extended by multilinearity. This allows arbitrary target-ring inputs
without assuming surjectivity of the coefficient homomorphism.
-/

universe u

namespace SHIGURE.RealizationFamilies.Marked

open Module CategoryTheory SHIGURE.TensorRealization
open scoped Matrix

noncomputable section

variable {sig : Signature.{u}} (generators rank : sig.SortType → ℕ)

/-- Scalar extension preserves each named standard basis vector. -/
private theorem map_freeBasis_apply {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (s : sig.SortType) (i j : Fin (rank s)) :
    f (freeBasis rank A s i j) = freeBasis rank B s i j := by
  classical
  simp only [freeBasis_apply, Pi.single_apply, apply_ite, map_one, map_zero]
  split_ifs <;> rfl

/-- Primitive preservation specializes along every coefficient ring homomorphism. -/
private theorem specialize_primitive_preservation
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (c d : OperationCoordinate sig rank → A)
    (M : ∀ s, Matrix (Fin (rank s)) (Fin (rank s)) A)
    (e : PrimitiveSymbol sig)
    (preserves : ∀ x, M (primitiveArity e).output *ᵥ
      primitiveOperation A (freeStructure rank A c) e x =
      primitiveOperation A (freeStructure rank A d) e (fun i => M i.1 *ᵥ x i))
    (x : ∀ i : TensorPosition (primitiveArity e).inputs, Fin (rank i.1) → B) :
    (M (primitiveArity e).output).map f *ᵥ
      primitiveOperation B (freeStructure rank B (fun z => f (c z))) e x =
      primitiveOperation B (freeStructure rank B (fun z => f (d z))) e
        (fun i => (M i.1).map f *ᵥ x i) := by
  let lhs := (Matrix.mulVecLin ((M (primitiveArity e).output).map f)).compMultilinearMap
    (primitiveOperation B (freeStructure rank B (fun z => f (c z))) e)
  let rhs := (primitiveOperation B (freeStructure rank B (fun z => f (d z))) e).compLinearMap
    (fun i => Matrix.mulVecLin ((M i.1).map f))
  have comparison : lhs = rhs := by
    apply Module.Basis.ext_multilinear (fun i : TensorPosition (primitiveArity e).inputs => freeBasis rank B i.1)
    intro v
    funext b
    have mappedBasis (i : TensorPosition (primitiveArity e).inputs) :
        f ∘ freeBasis rank A i.1 (v i) = freeBasis rank B i.1 (v i) :=
      funext (fun j => map_freeBasis_apply rank f i.1 (v i) j)
    have basisTuple : (fun i j => f (freeBasis rank A i.1 (v i) j)) =
        fun i => freeBasis rank B i.1 (v i) := funext mappedBasis
    have values : f ∘ primitiveOperation A (freeStructure rank A c) e
        (fun i => freeBasis rank A i.1 (v i)) =
        primitiveOperation B (freeStructure rank B (fun z => f (c z))) e
          (fun i => freeBasis rank B i.1 (v i)) := by
      funext j
      change f (primitiveOperation A (freeStructure rank A c) e _ j) = _
      rw [primitiveOperation_map, basisTuple]
    have inputs : (fun i j => f ((M i.1 *ᵥ freeBasis rank A i.1 (v i)) j)) =
        fun i => (M i.1).map f *ᵥ freeBasis rank B i.1 (v i) := by
      funext i j
      rw [f.map_mulVec, mappedBasis]
    have h := congrArg (fun y => f (y b)) (preserves (fun i => freeBasis rank A i.1 (v i)))
    dsimp only at h
    rw [f.map_mulVec, primitiveOperation_map, values, inputs] at h
    exact h
  exact MultilinearMap.congr_fun comparison x

/-- An invertible determinant remains invertible after coefficient change. -/
private theorem mappedMatrix_det_isUnit
    {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}
    (f : A →+* B) (M : Matrix (Fin n) (Fin n) A) (h : IsUnit M.det) :
    IsUnit (M.map f).det := by
  change IsUnit (f.mapMatrix M).det
  rw [← f.map_det M]
  exact h.map f

/-- The matrix basis equivalence has the stated multiplication map. -/
private theorem matrixLinearEquiv_toLinearMap
    {A : Type u} [CommRing A] (s : sig.SortType)
    (M : Matrix (Fin (rank s)) (Fin (rank s)) A) (h : IsUnit M.det) :
    (Matrix.toLinearEquiv (freeBasis rank A s) M h).toLinearMap = Matrix.mulVecLin M := by
  change Matrix.toLin (freeBasis rank A s) (freeBasis rank A s) M = Matrix.mulVecLin M
  simp only [freeBasis, Matrix.toLin_eq_toLin', Matrix.toLin'_apply']

variable {k : Type u} [CommRing k]
variable [Finite sig.SortType]
variable (I J : ChartIndex (sig := sig) generators rank)
variable {R : Type u} [CommRing R]

/-- Every specialization of an ambient overlap gives the actual change of
basis isomorphism of its two free primitive structures. No surjectivity
of the coefficient homomorphism is required. -/
def ambientTransitionSpecializeIso
    (f : Localization.Away (ambientOverlapDet (k := k) generators rank I J) →+* R) :
    freeStructure rank R (fun z => f (ambientTransition (k := k) generators rank I J
      (algebraMap _ _ (operationEntry k J z)))) ≅
    freeStructure rank R (fun z => f (algebraMap _ _ (operationEntry k I z))) :=
  structureIsoOfCarrierEquiv
    { onSort := fun s => Matrix.mulVecLin ((localizedChangeMatrix (k := k) generators rank I J s).map f)
      preservesTotal := fun op x => by
        have comparison := specialize_primitive_preservation rank f
          (fun z => ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z))
          (fun z => algebraMap _ _ (operationEntry k I z))
          (localizedChangeMatrix (k := k) generators rank I J) (.inl op)
          (ambientCoefficientChange_preserves_primitive generators rank I J (.inl op)) x
        have coefficients : (fun z => f (ambientTransition (k := k) generators rank I J
            (algebraMap _ _ (operationEntry k J z)))) =
            fun z => f (ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z)) := by
          funext z
          rw [ambientTransition_algebraMap]
        rw [coefficients]
        exact comparison
      preservesQuantity := fun q x => by
        have comparison := specialize_primitive_preservation rank f
          (fun z => ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z))
          (fun z => algebraMap _ _ (operationEntry k I z))
          (localizedChangeMatrix (k := k) generators rank I J) (.inr q)
          (ambientCoefficientChange_preserves_primitive generators rank I J (.inr q)) x
        have coefficients : (fun z => f (ambientTransition (k := k) generators rank I J
            (algebraMap _ _ (operationEntry k J z)))) =
            fun z => f (ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z)) := by
          funext z
          rw [ambientTransition_algebraMap]
        rw [coefficients]
        exact comparison }
    (fun s => Matrix.toLinearEquiv (freeBasis rank R s)
      ((localizedChangeMatrix (k := k) generators rank I J s).map f)
      (mappedMatrix_det_isUnit f _ (localizedChangeMatrix_det_isUnit generators rank I J s)))
    (fun s => (matrixLinearEquiv_toLinearMap rank s _ _).symm)

/-- The specialized chart isomorphism uses the specialized original
candidate matrix on every actual carrier module. -/
theorem ambientTransitionSpecializeIso_hom_onSort
    (f : Localization.Away (ambientOverlapDet (k := k) generators rank I J) →+* R)
    (s : sig.SortType) :
    (ambientTransitionSpecializeIso generators rank I J f).hom.onSort s =
      Matrix.mulVecLin ((localizedChangeMatrix (k := k) generators rank I J s).map f) := rfl

/-- Every marking vector is preserved by the same specialized change of
basis as the original primitive operations. -/
theorem ambientTransitionSpecializeIso_marking
    (f : Localization.Away (ambientOverlapDet (k := k) generators rank I J) →+* R)
    (s : sig.SortType) (x : Fin (generators s) → R) :
    (ambientTransitionSpecializeIso generators rank I J f).hom.onSort s
      ((Matrix.mulVecLin (fun a j => f (ambientTransition (k := k) generators rank I J
        (algebraMap _ _ (markingEntry k J s a j))))) x) =
      (Matrix.mulVecLin (fun a j => f (algebraMap _ _ (markingEntry k I s a j)))) x := by
  rw [ambientTransitionSpecializeIso_hom_onSort]
  change (localizedChangeMatrix (k := k) generators rank I J s).map f *ᵥ
    ((fun a j => f (ambientTransition (k := k) generators rank I J
      (algebraMap _ _ (markingEntry k J s a j)))) *ᵥ x) = _
  have matrix : ((fun a j => f (ambientTransition (k := k) generators rank I J
      (algebraMap _ _ (markingEntry k J s a j)))) : Matrix (Fin (rank s)) (Fin (generators s)) R) =
      @HMul.hMul (Matrix (Fin (rank s)) (Fin (rank s)) R)
        (Matrix (Fin (rank s)) (Fin (generators s)) R)
        (Matrix (Fin (rank s)) (Fin (generators s)) R) inferInstance
        (((localizedChangeMatrix (k := k) generators rank I J s)⁻¹).map f)
        (fun a j => f (algebraMap _ _ (markingEntry k I s a j))) := by
    ext a j
    rw [ambientTransition_marking, map_sum]
    exact Finset.sum_congr rfl (fun b _ => map_mul f _ _)
  rw [matrix, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.map_mul,
    Matrix.mul_nonsing_inv _ (localizedChangeMatrix_det_isUnit generators rank I J s),
    Matrix.map_one f f.map_zero f.map_one, Matrix.one_mul]
  rfl

end

end SHIGURE.RealizationFamilies.Marked
