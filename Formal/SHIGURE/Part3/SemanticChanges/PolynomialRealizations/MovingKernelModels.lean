import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingIdealSemantics
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.FixedNaturalModels

/-! # Actual models from points annihilating the moving ideal

The combined kernel condition supplies both independent endpoint Laws before
either endpoint is made into a model. It also supplies original primitive
preservation and the two prescribed closed reducts on every test algebra.

## Implementation notes

The models retain exactly the raw point's two natural structures, and the
change retains its entire matrix-derived family. The existing actual-model
and fixed-model constructors provide the categorical objects; no new
certificate or choice of replacement endpoint is used.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open CategoryTheory

/-- Keep model assembly polymorphic in the structure before specializing moving coordinates. -/
private def modelOfHolds {S : Type u} [CommRing S] {T : Theory.{u}}
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
    {r : T.signature.SortType → ℕ} (A : NaturalStructure S T.signature r)
    (laws : ∀ (U : Type u) [CommRing U] [Algebra S U], T.Holds (A.toStructure U)) :
    NaturalModel S T r := ⟨A, laws⟩

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  (φ : MovingPrimitiveRing R i m n d₀ d₁ D.fixedSorts →ₐ[R] S)
  (h : movingChangeIdeal E₀ E₁ d₀ d₁ D ≤ RingHom.ker φ.toRingHom)

/-- The kernel condition proves the source's original Laws at every S-algebra. -/
def movingSourceModel : NaturalModel S (equationTheory E₀) m :=
  modelOfHolds (T := equationTheory E₀)
    ((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D) (by
      intro U inst alg
      exact ((movingChangeIdeal_le_ker_iff_semantics E₀ E₁ d₀ d₁ D φ).1 h).1 U)

/-- The same condition proves the independently supplied target's original Laws. -/
def movingTargetModel : NaturalModel S (equationTheory E₁) n :=
  modelOfHolds (T := equationTheory E₁)
    ((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D) (by
      intro U inst alg
      exact ((movingChangeIdeal_le_ker_iff_semantics E₀ E₁ d₀ d₁ D φ).1 h).2.1 U)

/-- API readout: no source primitive family is replaced when imposing Laws. -/
@[simp] theorem movingSourceModel_val :
    (movingSourceModel E₀ E₁ d₀ d₁ D φ h).val =
      (movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D := rfl

/-- API readout: the independent target primitive family is retained as well. -/
@[simp] theorem movingTargetModel_val :
    (movingTargetModel E₀ E₁ d₀ d₁ D φ h).val =
      (movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D := rfl

/-- Source degree evidence is generated from the point's bounded coefficient array. -/
theorem movingSourceModel_hasDegreeBounds :
    (movingSourceModel E₀ E₁ d₀ d₁ D φ h).val.HasDegreeBounds d₀ := by
  rw [movingSourceModel_val]
  exact MovingRawPoint.sourceStructure_hasDegreeBounds d₀ d₁ D
    (movingAmbientPointEquiv d₀ d₁ D S φ)

/-- Target degree evidence is independently generated from its own bounded array. -/
theorem movingTargetModel_hasDegreeBounds :
    (movingTargetModel E₀ E₁ d₀ d₁ D φ h).val.HasDegreeBounds d₁ := by
  rw [movingTargetModel_val]
  exact MovingRawPoint.targetStructure_hasDegreeBounds d₀ d₁ D
    (movingAmbientPointEquiv d₀ d₁ D S φ)

section ActualPrimitives

variable (U : Type u) [CommRing U] [Algebra S U]

/-- Every actual source total operation retains its original raw-point value. -/
theorem movingSourceModel_total (f : sig₀.Total)
    (xs : Assignment (fun s => Fin (m s) → U) (sig₀.totalArity f).inputs) :
    ((movingSourceModel E₀ E₁ d₀ d₁ D φ h).evaluate U).obj.total f xs =
      (((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D).toStructure U).total
        f xs := rfl

/-- Every actual source quantity retains its original raw-point value. -/
theorem movingSourceModel_quantity (q : sig₀.Quantity)
    (xs : Assignment (fun s => Fin (m s) → U) (sig₀.quantityArity q).inputs) :
    ((movingSourceModel E₀ E₁ d₀ d₁ D φ h).evaluate U).obj.quantity q xs =
      (((movingAmbientPointEquiv d₀ d₁ D S φ).sourceStructure d₀ d₁ D).toStructure U).quantity
        q xs := rfl

/-- Actual target total operations retain their independent raw-point values. -/
theorem movingTargetModel_total (f : sig₁.Total)
    (xs : Assignment (fun s => Fin (n s) → U) (sig₁.totalArity f).inputs) :
    ((movingTargetModel E₀ E₁ d₀ d₁ D φ h).evaluate U).obj.total f xs =
      (((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D).toStructure U).total
        f xs := rfl

/-- Actual target quantities retain their independent raw-point values. -/
theorem movingTargetModel_quantity (q : sig₁.Quantity)
    (xs : Assignment (fun s => Fin (n s) → U) (sig₁.quantityArity q).inputs) :
    ((movingTargetModel E₀ E₁ d₀ d₁ D φ h).evaluate U).obj.quantity q xs =
      (((movingAmbientPointEquiv d₀ d₁ D S φ).targetStructure d₀ d₁ D).toStructure U).quantity
        q xs := rfl

end ActualPrimitives

/-- The kernel condition yields an actual fixed natural change between its original endpoints. -/
def movingFixedNaturalChange :
    FixedNaturalLinearChange i
      (movingSourceModel E₀ E₁ d₀ d₁ D φ h)
      (movingTargetModel E₀ E₁ d₀ d₁ D φ h) D.fixedSorts D.fixedRanks := by
  refine ⟨⟨(movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val.toNatural, ?_⟩, ?_⟩
  · apply (structureLinearPreservesAll_models_iff i
      (movingSourceModel E₀ E₁ d₀ d₁ D φ h)
      (movingTargetModel E₀ E₁ d₀ d₁ D φ h)
      (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val.toNatural).1
    rw [movingSourceModel_val, movingTargetModel_val]
    exact ((movingChangeIdeal_le_ker_iff_semantics E₀ E₁ d₀ d₁ D φ).1 h).2.2.1
  · exact (fixedMatrices_iff_fixesSharedSorts D.fixedSorts D.fixedRanks
      (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val).1
        (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.property

/-- API readout: the complete original matrix-derived natural family is retained. -/
@[simp] theorem movingFixedNaturalChange_family :
    (movingFixedNaturalChange E₀ E₁ d₀ d₁ D φ h).val.val =
      (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val.toNatural := rfl

/-- Extracting the constructed change returns the point's complete original H matrix. -/
theorem movingFixedNaturalChange_matrices :
    (movingFixedNaturalChange E₀ E₁ d₀ d₁ D φ h).val.val.matrices =
      (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val := by
  rw [movingFixedNaturalChange_family]
  exact StateMatrices.matrices_toNatural (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val

/-- The actual Part I arrow retains H on every sort over every S-algebra. -/
theorem movingFixedNaturalChange_toModelHom_apply
    (U : Type u) [CommRing U] [Algebra S U]
    (s : sig₀.SortType) (x : Fin (m s) → U) :
    ((movingFixedNaturalChange E₀ E₁ d₀ d₁ D φ h).val.toModelHom U).hom.onSort s x =
      (movingAmbientPointEquiv d₀ d₁ D S φ).2.2.val.toNatural.app U s x := rfl

/-- Source fixed coefficients are proved by the combined kernel condition. -/
theorem movingSourceModel_fixedPolynomialReduct :
    FixedPolynomialReduct D.sourceNames.val D.sourceRanks
      (movingSourceModel E₀ E₁ d₀ d₁ D φ h).val
      (D.data.baseChange (algebraMap R S)) := by
  rw [movingSourceModel_val]
  exact ((movingChangeIdeal_le_ker_iff_semantics E₀ E₁ d₀ d₁ D φ).1 h).2.2.2.1

/-- The target's independent fixed coefficients follow from the same kernel condition. -/
theorem movingTargetModel_fixedPolynomialReduct :
    FixedPolynomialReduct D.targetNames.val D.targetRanks
      (movingTargetModel E₀ E₁ d₀ d₁ D φ h).val
      (D.data.baseChange (algebraMap R S)) := by
  rw [movingTargetModel_val]
  exact ((movingChangeIdeal_le_ker_iff_semantics E₀ E₁ d₀ d₁ D φ).1 h).2.2.2.2

/-- Construct Definition 2.2's source object, deriving fixed-vocabulary emptiness from D. -/
def movingSourceFixedModel (U : Type u) [CommRing U] [Algebra S U] :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    FixedModel (equationTheory E₀) D.sourceNames
      ((D.data.baseChange (algebraMap R S)).toStructure U) := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact (movingSourceModel E₀ E₁ d₀ d₁ D φ h).toFixedModel D.sourceNames D.sourceRanks
    (D.data.baseChange (algebraMap R S))
    (movingSourceModel_fixedPolynomialReduct E₀ E₁ d₀ d₁ D φ h) U

/-- The target object has its own original model and the prescribed common fixed data. -/
def movingTargetFixedModel (U : Type u) [CommRing U] [Algebra S U] :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    FixedModel (equationTheory E₁) D.targetNames
      ((D.data.baseChange (algebraMap R S)).toStructure U) := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact (movingTargetModel E₀ E₁ d₀ d₁ D φ h).toFixedModel D.targetNames D.targetRanks
    (D.data.baseChange (algebraMap R S))
    (movingTargetModel_fixedPolynomialReduct E₀ E₁ d₀ d₁ D φ h) U

/-- The source fixed object retains the original model and its full actual fixed reduct. -/
theorem movingSourceFixedModel_readout (U : Type u) [CommRing U] [Algebra S U] :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    (movingSourceFixedModel E₀ E₁ d₀ d₁ D φ h U).model =
        (movingSourceModel E₀ E₁ d₀ d₁ D φ h).evaluate U ∧
      D.sourceNames.val.restrict
        (movingSourceFixedModel E₀ E₁ d₀ d₁ D φ h U).model.obj =
          (D.data.baseChange (algebraMap R S)).toStructure U := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact ⟨rfl, (movingSourceFixedModel E₀ E₁ d₀ d₁ D φ h U).fixed⟩

/-- The target fixed object retains its independent original model and full fixed reduct. -/
theorem movingTargetFixedModel_readout (U : Type u) [CommRing U] [Algebra S U] :
    letI : IsEmpty K.Rel := D.relIsEmpty
    letI : IsEmpty K.Partial := D.partialIsEmpty
    (movingTargetFixedModel E₀ E₁ d₀ d₁ D φ h U).model =
        (movingTargetModel E₀ E₁ d₀ d₁ D φ h).evaluate U ∧
      D.targetNames.val.restrict
        (movingTargetFixedModel E₀ E₁ d₀ d₁ D φ h U).model.obj =
          (D.data.baseChange (algebraMap R S)).toStructure U := by
  letI : IsEmpty K.Rel := D.relIsEmpty
  letI : IsEmpty K.Partial := D.partialIsEmpty
  exact ⟨rfl, (movingTargetFixedModel E₀ E₁ d₀ d₁ D φ h U).fixed⟩

end SHIGURE.PolynomialRealizations
