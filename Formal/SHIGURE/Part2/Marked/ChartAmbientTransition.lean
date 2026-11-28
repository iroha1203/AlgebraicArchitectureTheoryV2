import Formal.SHIGURE.Part2.Marked.ChartAmbientLawInvariant

/-! # Ambient localized chart transitions

Construction 6.4 uses the genuine inverse basis changes on the ambient
coordinate localizations and identifies the ideals of all written Laws.
-/

universe u v

namespace SHIGURE.RealizationFamilies.Marked

open Module CategoryTheory
open scoped Matrix TensorProduct

noncomputable section

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (generators rank : sig.SortType → ℕ)
variable [Finite sig.SortType]

omit [Finite sig.SortType] in
/-- Reconstructed finite-free multilinear operations apply an arbitrary
coefficient homomorphism to their actual values. -/
theorem operationOfCoefficients_map
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (a : Arity sig.SortType)
    (c : Fin (rank a.output) → (∀ i : TensorPosition a.inputs, Fin (rank i.1)) → A)
    (x : ∀ i : TensorPosition a.inputs, Fin (rank i.1) → A) (b : Fin (rank a.output)) :
    f (operationOfCoefficients rank A a c x b) =
      operationOfCoefficients rank B a (fun j v => f (c j v)) (fun i j => f (x i j)) b := by
  letI : Algebra A B := f.toAlgebra
  have h := freeCarrierBaseChange_operation (R := B) rank a c
    (fun i => (1 : B) ⊗ₜ[A] x i)
  rw [SHIGURE.TensorRealization.extendOperation_unit] at h
  simp only [freeCarrierBaseChange_unit] at h
  exact congrFun h b

omit [Finite sig.SortType] in
/-- The actual total and quantity operations of free charts commute with
coefficient homomorphisms on each input and output coordinate. -/
theorem primitiveOperation_map
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (c : OperationCoordinate sig rank → A) (e : PrimitiveSymbol sig)
    (x : ∀ i : TensorPosition (primitiveArity e).inputs, Fin (rank i.1) → A)
    (b : Fin (rank (primitiveArity e).output)) :
    f (primitiveOperation A (freeStructure rank A c) e x b) =
      primitiveOperation B (freeStructure rank B (fun z => f (c z))) e (fun i j => f (x i j)) b := by
  cases e with
  | inl op =>
    exact operationOfCoefficients_map rank f (sig.totalArity op)
      (fun j v => c ⟨.inl op, j, v⟩) x b
  | inr q =>
    exact operationOfCoefficients_map rank f (sig.quantityArity q)
      (fun j v => c ⟨.inr q, j, v⟩) x b

/-- The reverse candidate basis matrix is sent to the inverse original matrix.
API for the two successive coordinate changes in Construction 6.4. -/
theorem ambientLocalizationMap_changeMatrix
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    (localizedChangeMatrix (k := k) generators rank J I s).map
      (ambientLocalizationMap (k := k) generators rank I J).toRingHom =
      (localizedChangeMatrix (k := k) generators rank I J s)⁻¹ := by
  ext a b
  exact (ambientLocalizationMap_algebraMap generators rank I J _).trans
    (ambientCoefficientChange_oldColumns generators rank I J s a b)

/-- A ring homomorphism carries an invertible finite matrix inverse to
the inverse mapped matrix. API for chart basis cancellation. -/
theorem map_matrix_inv {A B : Type u} [CommRing A] [CommRing B]
    {n : Type v} [Fintype n] [DecidableEq n] (f : A →+* B) (M : Matrix n n A)
    (h : IsUnit M.det) : M⁻¹.map f = (M.map f)⁻¹ := by
  have hi := congrArg f.mapMatrix (Matrix.nonsing_inv_mul M h)
  simp only [map_mul, map_one, RingHom.mapMatrix_apply] at hi
  exact (Matrix.inv_eq_left_inv hi).symm

/-- The inverse reverse candidate matrix is sent to the original candidate
matrix. This is the matrix cancellation in the inverse coordinate change. -/
theorem ambientLocalizationMap_changeMatrix_inv
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    ((localizedChangeMatrix (k := k) generators rank J I s)⁻¹).map
      (ambientLocalizationMap (k := k) generators rank I J).toRingHom =
      localizedChangeMatrix (k := k) generators rank I J s := by
  rw [map_matrix_inv _ _ (localizedChangeMatrix_det_isUnit generators rank J I s),
    ambientLocalizationMap_changeMatrix]
  exact Matrix.nonsing_inv_nonsing_inv _ (localizedChangeMatrix_det_isUnit generators rank I J s)

/-- The raw localization map sends every marking vector by the inverse
candidate matrix, including the originally normalized columns. -/
theorem ambientLocalizationMap_marking
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType)
    (j : Fin (generators s)) :
    (fun a => ambientLocalizationMap (k := k) generators rank I J
      (algebraMap _ _ (markingEntry k J s a j))) =
    (localizedChangeMatrix (k := k) generators rank I J s)⁻¹ *ᵥ
      (fun a => algebraMap _ _ (markingEntry k I s a j)) := by
  funext a
  exact (ambientLocalizationMap_algebraMap generators rank I J _).trans
    (ambientCoefficientChange_marking generators rank I J s a j)

/-- Successive changes to the new basis and back preserve every marking
column. This is the marking-variable part of the localization inverse. -/
theorem ambientLocalizationMap_marking_roundtrip
    (I J : ChartIndex (sig := sig) generators rank) (s : sig.SortType)
    (j : Fin (generators s)) :
    (fun a => ambientLocalizationMap (k := k) generators rank I J
      (ambientLocalizationMap (k := k) generators rank J I
        (algebraMap _ _ (markingEntry k I s a j)))) =
      (fun a => algebraMap _ _ (markingEntry k I s a j)) := by
  let f := (ambientLocalizationMap (k := k) generators rank I J).toRingHom
  let v : Fin (rank s) → Localization.Away (ambientOverlapDet (k := k) generators rank I J) :=
    fun a => algebraMap _ _ (markingEntry k I s a j)
  calc
    _ = f ∘ (fun a => ambientLocalizationMap (k := k) generators rank J I
        (algebraMap _ _ (markingEntry k I s a j))) := rfl
    _ = f ∘ ((localizedChangeMatrix (k := k) generators rank J I s)⁻¹ *ᵥ
        (fun a => algebraMap _ _ (markingEntry k J s a j))) :=
      congrArg (fun w => f ∘ w) (ambientLocalizationMap_marking generators rank J I s j)
    _ = ((localizedChangeMatrix (k := k) generators rank J I s)⁻¹).map f *ᵥ
        (fun a => f (algebraMap _ _ (markingEntry k J s a j))) := funext (f.map_mulVec _ _)
    _ = localizedChangeMatrix (k := k) generators rank I J s *ᵥ
        ((localizedChangeMatrix (k := k) generators rank I J s)⁻¹ *ᵥ v) := by
      rw [ambientLocalizationMap_changeMatrix_inv]
      exact congrArg (fun w => localizedChangeMatrix (k := k) generators rank I J s *ᵥ w)
        (ambientLocalizationMap_marking generators rank I J s j)
    _ = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (localizedChangeMatrix_det_isUnit generators rank I J s), Matrix.one_mulVec]

/-- The two transported primitive operations cancel over the original
localized coefficient ring. The proof uses multilinearity and actual
matrix inverses, including empty input tuples and zero-rank modules. -/
theorem ambientLocalizationMap_primitive_roundtrip
    (I J : ChartIndex (sig := sig) generators rank) (e : PrimitiveSymbol sig)
    (x : ∀ i : TensorPosition (primitiveArity e).inputs,
      Fin (rank i.1) → Localization.Away (ambientOverlapDet (k := k) generators rank J I)) :
    (fun b => ambientLocalizationMap (k := k) generators rank I J
      (ambientTransportPrimitive (k := k) generators rank J I e x b)) =
    primitiveOperation _ (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k I z))) e
      (fun i b => ambientLocalizationMap (k := k) generators rank I J (x i b)) := by
  let f := (ambientLocalizationMap (k := k) generators rank I J).toRingHom
  let y (i : TensorPosition (primitiveArity e).inputs) (b : Fin (rank i.1)) := f (x i b)
  have inputs : (fun i b => f ((localizedChangeMatrix (k := k) generators rank J I i.1 *ᵥ x i) b)) =
      fun i => (localizedChangeMatrix (k := k) generators rank I J i.1)⁻¹ *ᵥ y i := by
    funext i b
    rw [f.map_mulVec]
    exact congrFun (congrArg (fun M => M *ᵥ y i)
      (ambientLocalizationMap_changeMatrix generators rank I J i.1)) b
  have coefficients : (fun z => f (algebraMap _ _ (operationEntry k J z))) =
      fun z => ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z) :=
    funext (fun z => ambientLocalizationMap_algebraMap generators rank I J (operationEntry k J z))
  have primitives :
      (fun b => f (primitiveOperation _
        (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k J z))) e
          (fun i => localizedChangeMatrix (k := k) generators rank J I i.1 *ᵥ x i) b)) =
      ambientTransportPrimitive (k := k) generators rank I J e
        (fun i => (localizedChangeMatrix (k := k) generators rank I J i.1)⁻¹ *ᵥ y i) := by
    funext b
    rw [primitiveOperation_map rank f]
    rw [coefficients, ambientCoefficientChange_primitive, inputs]
    rfl
  have cancelInputs :
      (fun i => localizedChangeMatrix (k := k) generators rank I J i.1 *ᵥ
        ((localizedChangeMatrix (k := k) generators rank I J i.1)⁻¹ *ᵥ y i)) = y := by
    funext i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (localizedChangeMatrix_det_isUnit generators rank I J i.1), Matrix.one_mulVec]
  calc
    _ = f ∘ ((localizedChangeMatrix (k := k) generators rank J I (primitiveArity e).output)⁻¹ *ᵥ
        primitiveOperation _ (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k J z))) e
          (fun i => localizedChangeMatrix (k := k) generators rank J I i.1 *ᵥ x i)) := rfl
    _ = ((localizedChangeMatrix (k := k) generators rank J I (primitiveArity e).output)⁻¹).map f *ᵥ
        (fun b => f (primitiveOperation _ (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k J z))) e
          (fun i => localizedChangeMatrix (k := k) generators rank J I i.1 *ᵥ x i) b)) :=
      funext (f.map_mulVec _ _)
    _ = localizedChangeMatrix (k := k) generators rank I J (primitiveArity e).output *ᵥ
        ambientTransportPrimitive (k := k) generators rank I J e
          (fun i => (localizedChangeMatrix (k := k) generators rank I J i.1)⁻¹ *ᵥ y i) := by
      rw [ambientLocalizationMap_changeMatrix_inv, primitives]
    _ = _ := by
      change localizedChangeMatrix (k := k) generators rank I J (primitiveArity e).output *ᵥ
        ((localizedChangeMatrix (k := k) generators rank I J (primitiveArity e).output)⁻¹ *ᵥ
          primitiveOperation _ (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k I z))) e
            (fun i => localizedChangeMatrix (k := k) generators rank I J i.1 *ᵥ
              ((localizedChangeMatrix (k := k) generators rank I J i.1)⁻¹ *ᵥ y i))) = _
      rw [cancelInputs, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
        (localizedChangeMatrix_det_isUnit generators rank I J (primitiveArity e).output), Matrix.one_mulVec]
      rfl

omit [Finite sig.SortType] in
/-- Evaluating a free primitive on standard basis vectors reads its
independently specified coefficient. -/
theorem primitiveOperation_basis {A : Type u} [CommRing A]
    (c : OperationCoordinate sig rank → A) (e : PrimitiveSymbol sig)
    (b : Fin (rank (primitiveArity e).output))
    (v : ∀ i : TensorPosition (primitiveArity e).inputs, Fin (rank i.1)) :
    primitiveOperation A (freeStructure rank A c) e (fun i => freeBasis rank A i.1 (v i)) b =
      c ⟨e, b, v⟩ := by
  cases e with
  | inl op =>
    exact operationOfCoefficients_basis rank A (sig.totalArity op)
      (fun j v => c ⟨.inl op, j, v⟩) b v
  | inr q =>
    exact operationOfCoefficients_basis rank A (sig.quantityArity q)
      (fun j v => c ⟨.inr q, j, v⟩) b v

/-- The two inverse basis changes preserve each original primitive
coefficient, as read from the actual multilinear maps. -/
theorem ambientLocalizationMap_operation_roundtrip
    (I J : ChartIndex (sig := sig) generators rank) (z : OperationCoordinate sig rank) :
    ambientLocalizationMap (k := k) generators rank I J
      (ambientLocalizationMap (k := k) generators rank J I
        (algebraMap _ _ (operationEntry k I z))) =
    algebraMap _ _ (operationEntry k I z) := by
  obtain ⟨e, b, v⟩ := z
  rw [ambientLocalizationMap_algebraMap]
  change ambientLocalizationMap (k := k) generators rank I J
    (MvPolynomial.aeval (ambientCoefficientAssignment (k := k) generators rank J I)
      (MvPolynomial.X (Sum.inr ⟨e, b, v⟩))) = _
  rw [MvPolynomial.aeval_X]
  have h := congrFun (ambientLocalizationMap_primitive_roundtrip (k := k) generators rank I J e
    (fun i => freeBasis rank _ i.1 (v i))) b
  have units : (fun i a => ambientLocalizationMap (k := k) generators rank I J
      ((freeBasis rank _ i.1 (v i)) a)) =
      (fun i => freeBasis rank (Localization.Away (ambientOverlapDet (k := k) generators rank I J)) i.1 (v i)) := by
    funext i a
    simp only [freeBasis_apply, Pi.single_apply, apply_ite, map_one, map_zero]
    split_ifs <;> rfl
  rw [units, primitiveOperation_basis] at h
  exact h

/-- The explicit localization maps are inverse on the whole localized
ambient coordinate rings, proved on all independent marking and primitive entries. -/
theorem ambientLocalizationMap_comp_reverse
    (I J : ChartIndex (sig := sig) generators rank) :
    (ambientLocalizationMap (k := k) generators rank I J).comp
      (ambientLocalizationMap (k := k) generators rank J I) = AlgHom.id k _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (ambientOverlapDet (k := k) generators rank I J))
  apply MvPolynomial.algHom_ext
  intro z
  cases z with
  | inl z =>
    obtain ⟨s, a, j, outside⟩ := z
    change ambientLocalizationMap (k := k) generators rank I J
      (ambientLocalizationMap (k := k) generators rank J I (algebraMap _ _ (MvPolynomial.X _))) =
      algebraMap _ _ (MvPolynomial.X _)
    rw [← markingEntry_unselected k I s a j outside]
    exact congrFun (ambientLocalizationMap_marking_roundtrip generators rank I J s j) a
  | inr z =>
    change ambientLocalizationMap (k := k) generators rank I J
      (ambientLocalizationMap (k := k) generators rank J I (algebraMap _ _ (operationEntry k I z))) =
      algebraMap _ _ (operationEntry k I z)
    exact ambientLocalizationMap_operation_roundtrip generators rank I J z

/-- A chart's own selected marking columns form the identity matrix,
also after passing to the ambient localization. -/
theorem localizedChangeMatrix_self
    (I : ChartIndex (sig := sig) generators rank) (s : sig.SortType) :
    localizedChangeMatrix (k := k) generators rank I I s = 1 := by
  classical
  ext a b
  simp only [localizedChangeMatrix, markingEntry_selected, apply_ite, map_one, map_zero, Matrix.one_apply]
  split_ifs <;> rfl

/-- Transport through the original selected basis preserves the actual
primitive multilinear map. -/
theorem ambientTransportPrimitive_self
    (I : ChartIndex (sig := sig) generators rank) (e : PrimitiveSymbol sig)
    (x : ∀ i : TensorPosition (primitiveArity e).inputs,
      Fin (rank i.1) → Localization.Away (ambientOverlapDet (k := k) generators rank I I)) :
    ambientTransportPrimitive (k := k) generators rank I I e x =
      primitiveOperation _ (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k I z))) e x := by
  change (localizedChangeMatrix (k := k) generators rank I I (primitiveArity e).output)⁻¹ *ᵥ
    primitiveOperation _ (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k I z))) e
      (fun i => localizedChangeMatrix (k := k) generators rank I I i.1 *ᵥ x i) = _
  simp only [localizedChangeMatrix_self, inv_one, Matrix.one_mulVec]

/-- The raw localization map for a chart's original basis is the identity
on every independent coordinate, and hence on the entire localization. -/
theorem ambientLocalizationMap_self
    (I : ChartIndex (sig := sig) generators rank) :
    ambientLocalizationMap (k := k) generators rank I I = AlgHom.id k _ := by
  apply IsLocalization.algHom_ext (Submonoid.powers (ambientOverlapDet (k := k) generators rank I I))
  apply MvPolynomial.algHom_ext
  intro z
  cases z with
  | inl z =>
    obtain ⟨s, a, j, outside⟩ := z
    change ambientLocalizationMap (k := k) generators rank I I
      ((algebraMap (ChartAmbient k I) (Localization.Away (ambientOverlapDet (k := k) generators rank I I)))
        (MvPolynomial.X (Sum.inl ⟨s,a,⟨j,outside⟩⟩))) =
      (algebraMap (ChartAmbient k I) (Localization.Away (ambientOverlapDet (k := k) generators rank I I)))
        (MvPolynomial.X (Sum.inl ⟨s,a,⟨j,outside⟩⟩))
    rw [← markingEntry_unselected k I s a j outside]
    have h := congrFun (ambientLocalizationMap_marking (k := k) generators rank I I s j) a
    simpa only [localizedChangeMatrix_self, inv_one, Matrix.one_mulVec] using h
  | inr z =>
    obtain ⟨e, b, v⟩ := z
    change ambientLocalizationMap (k := k) generators rank I I
      (algebraMap _ _ (operationEntry k I ⟨e,b,v⟩)) =
      algebraMap (ChartAmbient k I) (Localization.Away (ambientOverlapDet (k := k) generators rank I I))
        (operationEntry k I ⟨e,b,v⟩)
    rw [ambientLocalizationMap_algebraMap]
    change MvPolynomial.aeval (ambientCoefficientAssignment (k := k) generators rank I I)
      (MvPolynomial.X (Sum.inr ⟨e,b,v⟩)) = _
    rw [MvPolynomial.aeval_X]
    change ambientTransportPrimitive (k := k) generators rank I I e
      (fun i => freeBasis rank _ i.1 (v i)) b = _
    rw [ambientTransportPrimitive_self, primitiveOperation_basis]

/-- Formula (6.3) on ambient localization rings, before taking Law quotients. -/
def ambientTransition (I J : ChartIndex (sig := sig) generators rank) :
    Localization.Away (ambientOverlapDet (k := k) generators rank J I) ≃ₐ[k]
      Localization.Away (ambientOverlapDet (k := k) generators rank I J) :=
  AlgEquiv.ofAlgHom (ambientLocalizationMap generators rank I J)
    (ambientLocalizationMap generators rank J I)
    (ambientLocalizationMap_comp_reverse generators rank I J)
    (ambientLocalizationMap_comp_reverse generators rank J I)

/-- The ambient equivalence extends the independently defined polynomial
coefficient map, retaining its actual inverse-matrix formulas. -/
theorem ambientTransition_algebraMap
    (I J : ChartIndex (sig := sig) generators rank) (a : ChartAmbient k J) :
    ambientTransition (k := k) generators rank I J (algebraMap _ _ a) =
      ambientCoefficientChange (k := k) generators rank I J a :=
  ambientLocalizationMap_algebraMap generators rank I J a

/-- The ambient equivalence and the polynomial coefficient change agree
as algebra homomorphisms on the original ambient ring. -/
theorem ambientTransition_comp_algebraMap
    (I J : ChartIndex (sig := sig) generators rank) :
    (ambientTransition (k := k) generators rank I J).toAlgHom.comp
      (Algebra.algHom k (ChartAmbient k J)
        (Localization.Away (ambientOverlapDet (k := k) generators rank J I))) =
      ambientCoefficientChange (k := k) generators rank I J := by
  apply AlgHom.ext
  intro a
  exact ambientTransition_algebraMap generators rank I J a

/-- Reversing the chosen bases gives the inverse ambient coefficient equivalence. -/
theorem ambientTransition_reverse (I J : ChartIndex (sig := sig) generators rank) :
    (ambientTransition (k := k) generators rank I J).symm =
      ambientTransition (k := k) generators rank J I := by
  ext x
  rfl

/-- The ambient coefficient equivalence for the original basis is the identity. -/
theorem ambientTransition_self (I : ChartIndex (sig := sig) generators rank) :
    ambientTransition (k := k) generators rank I I = AlgEquiv.refl := by
  ext x
  exact AlgHom.congr_fun (ambientLocalizationMap_self generators rank I) x

/-- The normalized marking rows transform by the inverse candidate basis matrix. -/
theorem ambientTransition_marking (I J : ChartIndex (sig := sig) generators rank)
    (s : sig.SortType) (a : Fin (rank s)) (j : Fin (generators s)) :
    ambientTransition (k := k) generators rank I J
      (algebraMap _ _ (markingEntry k J s a j)) =
      ∑ b, (localizedChangeMatrix (k := k) generators rank I J s)⁻¹ a b *
        algebraMap _ _ (markingEntry k I s b j) := by
  exact (ambientLocalizationMap_algebraMap generators rank I J _).trans
    (ambientCoefficientChange_marking generators rank I J s a j)

/-- The original primitive multilinear maps transform by the same formula
as (6.3), including nullary operations and zero-rank input or output sorts. -/
theorem ambientTransition_primitive (I J : ChartIndex (sig := sig) generators rank)
    (e : PrimitiveSymbol sig)
    (x : ∀ i : TensorPosition (primitiveArity e).inputs,
      Fin (rank i.1) → Localization.Away (ambientOverlapDet (k := k) generators rank I J)) :
    primitiveOperation _
        (freeStructure rank _ (fun z => ambientTransition (k := k) generators rank I J
          (algebraMap _ _ (operationEntry k J z)))) e x =
      (localizedChangeMatrix (k := k) generators rank I J (primitiveArity e).output)⁻¹ *ᵥ
        primitiveOperation _
          (freeStructure rank _ (fun z => algebraMap _ _ (operationEntry k I z))) e
            (fun i => localizedChangeMatrix (k := k) generators rank I J i.1 *ᵥ x i) := by
  have coefficients : (fun z => ambientTransition (k := k) generators rank I J
      (algebraMap _ _ (operationEntry k J z))) =
      fun z => ambientCoefficientChange (k := k) generators rank I J (operationEntry k J z) :=
    funext (fun z => ambientLocalizationMap_algebraMap generators rank I J (operationEntry k J z))
  rw [coefficients, ambientCoefficientChange_primitive]
  rfl

omit [Finite sig.SortType] in
/-- Opposite residual containments along a ring equivalence give ideal equality. -/
private theorem ideal_map_eq_of_bilateral {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (I : Ideal A) (J : Ideal B)
    (forward : Ideal.map e.toRingHom I ≤ J)
    (backward : Ideal.map e.symm.toRingHom J ≤ I) : Ideal.map e.toRingHom I = J := by
  apply le_antisymm forward
  have comp : e.toRingHom.comp e.symm.toRingHom = RingHom.id B := by
    ext b
    exact e.apply_symm_apply b
  calc
    J = Ideal.map e.toRingHom (Ideal.map e.symm.toRingHom J) := by
      rw [Ideal.map_map, comp, Ideal.map_id]
    _ ≤ Ideal.map e.toRingHom I := Ideal.map_mono backward

/-- Formula (6.3) carries all tensor and all polynomial Law residual ideals
to each other; no finite Law-family hypothesis is imposed. -/
theorem ambientTransition_residualIdeal (I J : ChartIndex (sig := sig) generators rank) :
    Ideal.map (ambientTransition (k := k) generators rank I J).toRingHom
      (Ideal.map (algebraMap (ChartAmbient k J)
        (Localization.Away (ambientOverlapDet (k := k) generators rank J I)))
          (chartLawIdeal rank J P)) =
      Ideal.map (algebraMap (ChartAmbient k I)
        (Localization.Away (ambientOverlapDet (k := k) generators rank I J)))
          (chartLawIdeal rank I P) := by
  have containment (I J : ChartIndex (sig := sig) generators rank) :
      Ideal.map (ambientTransition (k := k) generators rank I J).toRingHom
        (Ideal.map (algebraMap (ChartAmbient k J)
          (Localization.Away (ambientOverlapDet (k := k) generators rank J I)))
            (chartLawIdeal rank J P)) ≤
        Ideal.map (algebraMap (ChartAmbient k I)
          (Localization.Away (ambientOverlapDet (k := k) generators rank I J)))
            (chartLawIdeal rank I P) := by
    rw [Ideal.map_map]
    have coefficients : (ambientTransition (k := k) generators rank I J).toRingHom.comp
        (algebraMap (ChartAmbient k J)
          (Localization.Away (ambientOverlapDet (k := k) generators rank J I))) =
        (ambientCoefficientChange (k := k) generators rank I J).toRingHom :=
      congrArg AlgHom.toRingHom (ambientTransition_comp_algebraMap generators rank I J)
    rw [coefficients]
    exact ambientCoefficientChange_lawIdeal_le P generators rank I J
  apply ideal_map_eq_of_bilateral (ambientTransition (k := k) generators rank I J).toRingEquiv _ _
    (containment I J)
  exact containment J I


end

end SHIGURE.RealizationFamilies.Marked
