import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialEndpointAffinePoints

/-! # All original rectangular endpoint isomorphisms and finite chart points

The inverse reads the actual full natural hom and inverse matrices. Their
primitive preservation and two inverse laws discharge precisely the generated
finite chart equations. Both round trips return the original tuple and the
original whole native isomorphism. No completed chart equivalence is an input.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAffine

open CategoryTheory MvPolynomial PolynomialRealizations SemanticChanges
  SemanticChanges.CompletionCandidates FinitePolynomialCandidateBaseChange

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  (P : PolynomialDiagramSpec k) (v : P.shape.Vertex)
  (n : (P.signature v).SortType → ℕ) (B : NaturalModel R (P.theory v) n)
  {S : Type u} [CommRing S] [Algebra (BaseRing (R := R) P) S]

/-- The original P input proves that this endpoint theory has no relations. -/
local instance endpointRelationEmpty : IsEmpty (P.theory v).signature.Rel :=
  P.relationEmpty v

/-- The original P input proves that this endpoint theory has no partial operations. -/
local instance endpointPartialEmpty : IsEmpty (P.theory v).signature.Partial :=
  P.partialEmpty v

/-- Every projection and proof in this file uses the same existing owning
NaturalModels category dictionary; no new category structure is defined. -/
local instance endpointNaturalCategory : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
  @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)

/-- The actual entire native isomorphism type, with the owning category
dictionary fixed explicitly and no equality of endpoint ranks. -/
abbrev NativeEndpointIso :=
  letI : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
    @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
  (⟨P.rank v,pointSourceModel (R := R) (S := S) P v⟩ : NaturalModels S (P.theory v)) ≅
    ⟨n,pointTargetModel (S := S) P v n B⟩

/-- The actual hom and inverse families supply every original coordinate entry. -/
def isoValues (α : NativeEndpointIso P v n B (S := S)) : Variable P v n → S
  | .inl ⟨s,i,j⟩ => α.hom.val.matrices s i j
  | .inr ⟨s,i,j⟩ => α.inv.val.matrices s i j

/-- Source specialization depends only on the coefficient structure map,
before imposing any coordinate equation or constructing any chart point. -/
theorem raw_source_structure (z : Variable P v n → S) :
    (source (R := R) P v n).baseChange (MvPolynomial.aeval z).toRingHom =
      (pointSourceModel (R := R) (S := S) P v).val := by
  change (((universalDiagram (R := R) P).models v).val.baseChange
    (MvPolynomial.C : BaseRing (R := R) P →+* Ambient (R := R) P v n)).baseChange
      (MvPolynomial.aeval z).toRingHom = _
  rw [NaturalStructure.baseChange_comp]
  apply congrArg (((universalDiagram (R := R) P).models v).val.baseChange)
  exact RingHom.ext (fun a => MvPolynomial.aeval_C z a)

/-- The same unconditional specialization statement holds for the original
fixed model over R; it avoids using a chart point while constructing one. -/
theorem raw_target_structure (z : Variable P v n → S) :
    (target (R := R) P v n B).baseChange (MvPolynomial.aeval z).toRingHom =
      (pointTargetModel (S := S) P v n B).val := by
  change ((B.baseChange (R' := BaseRing (R := R) P)
    (algebraMap R (BaseRing (R := R) P))).val.baseChange
      (MvPolynomial.C : BaseRing (R := R) P →+* Ambient (R := R) P v n)).baseChange
        (MvPolynomial.aeval z).toRingHom = _
  rw [NaturalStructure.baseChange_comp]
  apply congrArg ((B.baseChange (R' := BaseRing (R := R) P)
    (algebraMap R (BaseRing (R := R) P))).val.baseChange)
  exact RingHom.ext (fun a => MvPolynomial.aeval_C z a)

/-- The original forward coordinate family specializes to all matrices of α.hom. -/
theorem iso_forward_map (α : NativeEndpointIso P v n B (S := S)) :
    (forward (R := R) P v n).map (MvPolynomial.aeval (isoValues P v n B α)).toRingHom =
      α.hom.val.matrices := by
  funext s i j
  exact MvPolynomial.aeval_X _ _

/-- The original reverse coordinate family specializes to all matrices of α.inv. -/
theorem iso_reverse_map (α : NativeEndpointIso P v n B (S := S)) :
    (reverse (R := R) P v n).map (MvPolynomial.aeval (isoValues P v n B α)).toRingHom =
      α.inv.val.matrices := by
  funext s i j
  exact MvPolynomial.aeval_X _ _

/-- Every original primitive coefficient equation follows from the actual
native hom and inverse preservation on every coefficient algebra. -/
theorem iso_residual_coeff_vanish (α : NativeEndpointIso P v n B (S := S))
    (s : ResidualSlot P v n) (ν : residualVariables P v n s →₀ ℕ) :
    MvPolynomial.aeval (isoValues P v n B α)
      (coeff ν (residualPolynomial (R := R) P v n B s)) = 0 := by
  have forwardPres := (structureLinearPreservesAll_models_iff
    (Interpretation.identity (P.theory v))
    (pointSourceModel (R := R) (S := S) P v) (pointTargetModel (S := S) P v n B)
    α.hom.val).mpr α.hom.property
  have reversePres := (structureLinearPreservesAll_models_iff
    (Interpretation.identity (P.theory v))
    (pointTargetModel (S := S) P v n B) (pointSourceModel (R := R) (S := S) P v)
    α.inv.val).mpr α.inv.property
  have forwardZero := (structureLinearPreservesAll_iff_coeff_zero
    (Interpretation.identity (P.theory v))
    (pointSourceModel (R := R) (S := S) P v).val (pointTargetModel (S := S) P v n B).val
    α.hom.val.matrices).mp (by
      simpa only [NaturalLinearStateFamily.toNatural_matrices] using forwardPres)
  have reverseZero := (structureLinearPreservesAll_iff_coeff_zero
    (Interpretation.identity (P.theory v))
    (pointTargetModel (S := S) P v n B).val (pointSourceModel (R := R) (S := S) P v).val
    α.inv.val.matrices).mp (by
      simpa only [NaturalLinearStateFamily.toNatural_matrices] using reversePres)
  rcases s with (⟨f,j⟩ | ⟨q,j⟩) | (⟨f,j⟩ | ⟨q,j⟩)
  · have h := totalStructureLinearResidual_coeff_baseChange
      (Interpretation.identity (P.theory v)) (source (R := R) P v n) (target (R := R) P v n B)
      (forward (R := R) P v n) (MvPolynomial.aeval (isoValues P v n B α)).toRingHom f j ν
    rw [raw_source_structure, raw_target_structure, iso_forward_map] at h
    exact h.symm.trans (forwardZero.1 f j ν)
  · have h := quantityStructureLinearResidual_coeff_baseChange
      (Interpretation.identity (P.theory v)) (source (R := R) P v n) (target (R := R) P v n B)
      (forward (R := R) P v n) (MvPolynomial.aeval (isoValues P v n B α)).toRingHom q j ν
    rw [raw_source_structure, raw_target_structure, iso_forward_map] at h
    exact h.symm.trans (forwardZero.2 q j ν)
  · have h := totalStructureLinearResidual_coeff_baseChange
      (Interpretation.identity (P.theory v)) (target (R := R) P v n B) (source (R := R) P v n)
      (reverse (R := R) P v n) (MvPolynomial.aeval (isoValues P v n B α)).toRingHom f j ν
    rw [raw_target_structure, raw_source_structure, iso_reverse_map] at h
    exact h.symm.trans (reverseZero.1 f j ν)
  · have h := quantityStructureLinearResidual_coeff_baseChange
      (Interpretation.identity (P.theory v)) (target (R := R) P v n B) (source (R := R) P v n)
      (reverse (R := R) P v n) (MvPolynomial.aeval (isoValues P v n B α)).toRingHom q j ν
    rw [raw_target_structure, raw_source_structure, iso_reverse_map] at h
    exact h.symm.trans (reverseZero.2 q j ν)

/-- Both original matrix-product equations follow from the whole native
isomorphism's actual hom-inverse and inverse-hom equalities. -/
theorem iso_inverse_vanish (α : NativeEndpointIso P v n B (S := S))
    (slot : InverseSlot P v n) :
    MvPolynomial.aeval (isoValues P v n B α) (inversePolynomial (R := R) P v n slot) = 0 := by
  letI : Category.{u+1,u+1} (NaturalModels S (P.theory v)) :=
    @NaturalModels.instCategory S inferInstance (P.theory v) (P.relationEmpty v) (P.partialEmpty v)
  rcases slot with ⟨s,i,j⟩ | ⟨s,i,j⟩
  · have families : α.inv.val.comp α.hom.val = identityLinearStateFamily S (P.rank v) :=
      congrArg Subtype.val α.hom_inv_id
    have matrices := congrArg NaturalLinearStateFamily.matrices families
    rw [NaturalLinearStateFamily.matrices_comp, identityLinearStateFamily_matrices] at matrices
    have entry := congrArg (fun M : StateMatrices S id (P.rank v) (P.rank v) => M s i j) matrices
    have zero : (∑ q : Fin (n s), α.inv.val.matrices s i q * α.hom.val.matrices s q j) -
        (if i = j then 1 else 0) = 0 := sub_eq_zero.mpr (by
      simpa only [StateMatrices.comp, StateMatrices.identity, Matrix.mul_apply, Matrix.one_apply] using entry)
    simpa only [inversePolynomial, map_sub, map_sum, map_mul, apply_ite,
      map_one, map_zero, forward, reverse, MvPolynomial.aeval_X, isoValues] using zero
  · have families : α.hom.val.comp α.inv.val = identityLinearStateFamily S n :=
      congrArg Subtype.val α.inv_hom_id
    have matrices := congrArg NaturalLinearStateFamily.matrices families
    rw [NaturalLinearStateFamily.matrices_comp, identityLinearStateFamily_matrices] at matrices
    have entry := congrArg (fun M : StateMatrices S id n n => M s i j) matrices
    have zero : (∑ q : Fin (P.rank v s), α.hom.val.matrices s i q * α.inv.val.matrices s q j) -
        (if i = j then 1 else 0) = 0 := sub_eq_zero.mpr (by
      simpa only [StateMatrices.comp, StateMatrices.identity, Matrix.mul_apply, Matrix.one_apply] using entry)
    simpa only [inversePolynomial, map_sub, map_sum, map_mul, apply_ite,
      map_one, map_zero, forward, reverse, MvPolynomial.aeval_X, isoValues] using zero

/-- Every finite generator vanishes on the extracted whole native data. -/
theorem iso_generators_vanish (α : NativeEndpointIso P v n B (S := S))
    (g : Ambient (R := R) P v n) (hg : g ∈ generators (R := R) P v n B) :
    MvPolynomial.aeval (isoValues P v n B α) g = 0 := by
  classical
  rcases Finset.mem_union.mp hg with hg | hg
  · obtain ⟨s,hs⟩ := (mem_finitePolynomialCoefficients (residualPolynomial (R := R) P v n B) g).mp hg
    obtain ⟨ν,_,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hs
    exact iso_residual_coeff_vanish P v n B α s ν
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact iso_inverse_vanish P v n B α i

/-- The same extracted forward and inverse entries construct a point of
the generated chart, using only the original native isomorphism laws. -/
def pointOfIso (α : NativeEndpointIso P v n B (S := S)) :
    (chart (R := R) P v n B).Point (R := S) := by
  refine ⟨fun i => isoValues P v n B α ((coordinateEnumeration P v n).symm i), ?_⟩
  constructor
  · intro i
    let g := ((generators (R := R) P v n B).equivFin.symm i).val
    change MvPolynomial.aeval
      (fun j => isoValues P v n B α ((coordinateEnumeration P v n).symm j))
      (rename (coordinateEnumeration P v n) g) = 0
    calc
      _ = MvPolynomial.aeval (isoValues P v n B α) g := by
        rw [MvPolynomial.aeval_rename]
        apply congrArg (fun z : Variable P v n → S => MvPolynomial.aeval z g)
        funext c
        exact congrArg (isoValues P v n B α) ((coordinateEnumeration P v n).symm_apply_apply c)
      _ = 0 := iso_generators_vanish P v n B α g
        ((generators (R := R) P v n B).equivFin.symm i).property
  · intro i
    exact Fin.elim0 i

/-- The forward native matrix of a generated point is its entire original forward array. -/
theorem pointIso_hom_matrices (x : (chart (R := R) P v n B).Point (R := S)) :
    (pointIso P v n B x).hom.val.matrices = pointForward P v n B x :=
  StateMatrices.matrices_toNatural _

/-- The inverse native matrix is likewise the entire original reverse array. -/
theorem pointIso_inv_matrices (x : (chart (R := R) P v n B).Point (R := S)) :
    (pointIso P v n B x).inv.val.matrices = pointReverse P v n B x :=
  StateMatrices.matrices_toNatural _

/-- All original forward and reverse entries return after constructing a native isomorphism. -/
theorem pointOfIso_pointIso (x : (chart (R := R) P v n B).Point (R := S)) :
    pointOfIso P v n B (pointIso P v n B x) = x := by
  have values : isoValues P v n B (pointIso P v n B x) = pointValues P v n B x := by
    funext c
    rcases c with ⟨s,i,j⟩ | ⟨s,i,j⟩
    · change (pointIso P v n B x).hom.val.matrices s i j = pointForward P v n B x s i j
      rw [pointIso_hom_matrices]
    · change (pointIso P v n B x).inv.val.matrices s i j = pointReverse P v n B x s i j
      rw [pointIso_inv_matrices]
  apply Subtype.ext
  funext i
  change isoValues P v n B (pointIso P v n B x) ((coordinateEnumeration P v n).symm i) = x.val i
  rw [values]
  exact congrArg x.val ((coordinateEnumeration P v n).apply_symm_apply i)

/-- Reconstructing an extracted chart point returns the actual whole native isomorphism. -/
theorem pointIso_pointOfIso (α : NativeEndpointIso P v n B (S := S)) :
    pointIso P v n B (pointOfIso P v n B α) = α := by
  apply Iso.ext
  apply Subtype.ext
  apply NaturalLinearStateFamily.matrices_injective
  rw [pointIso_hom_matrices]
  funext s i j
  change isoValues P v n B α
    ((coordinateEnumeration P v n).symm (coordinateEnumeration P v n (Sum.inl ⟨s,i,j⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The generated finite chart and all original rectangular native endpoint
isomorphisms are equivalent, with both whole-object round trips proved. -/
def pointIsoEquiv : (chart (R := R) P v n B).Point (R := S) ≃ NativeEndpointIso P v n B (S := S) where
  toFun := pointIso P v n B
  invFun := pointOfIso P v n B
  left_inv := pointOfIso_pointIso P v n B
  right_inv := pointIso_pointOfIso P v n B

end SHIGURE.ConstrainedChanges.FinitePolynomialEndpointAffine
