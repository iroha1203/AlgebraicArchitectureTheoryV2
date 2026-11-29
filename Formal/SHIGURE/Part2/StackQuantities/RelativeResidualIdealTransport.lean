import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualCrossSplitting
import Formal.SHIGURE.Part2.StackQuantities.CopyingLabelTransport
import Mathlib.LinearAlgebra.Finsupp.Supported

/-! # Original written Law ideals under actual splitting comparisons

These theorems compare the full written coefficient ideals. They do not
use the image ideal on each test as the Cartesian residual source: that
source must still be pulled back from the original atlas ideal module.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualIdealTransport
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualComparisons ResidualCharts ResidualTransport ResidualLocalization
open ResidualCrossSplitting CopyingLabelTransport
open scoped TensorProduct Classical
universe u v

/-- A linear equivalence whose composite with `e` is the identity equals
the inverse of `e`. -/
private theorem linearEquiv_symm_eq_of_trans {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (e : M ≃ₗ[R] N) (f : N ≃ₗ[R] M) (h : e.trans f = LinearEquiv.refl R M) :
    e.symm = f := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  rw [LinearEquiv.symm_apply_apply]
  exact (congrArg (fun g : M ≃ₗ[R] M => g x) h).symm

/-- The span of allowed tuple basis vectors is the submodule of finitely
supported coefficient rows supported on the allowed tuples. -/
private theorem admissibleTupleModule_eq_supported {R : Type u} [CommRing R]
    {ι : Type v} (D : ι → Type u) (allowed : Set (∀ i, D i)) :
    admissibleTupleModule (R := R) D allowed = Finsupp.supported R R allowed := by
  unfold admissibleTupleModule
  rw [Finsupp.supported_eq_span_single]
  congr 1
  ext x
  constructor
  · rintro ⟨γ, hγ, h⟩
    exact ⟨γ, hγ, h.symm⟩
  · rintro ⟨γ, hγ, h⟩
    exact ⟨γ, hγ, h.symm⟩

/-- A linear map sends the supported submodule on `A` into that on `B`
when each unit basis vector with label in `A` maps into the latter. -/
private theorem supported_map_le_of_single {R : Type u} [CommRing R] {X Y : Type u}
    (f : (X →₀ R) →ₗ[R] (Y →₀ R)) (A : Set X) (B : Set Y)
    (h : ∀ x ∈ A, f (Finsupp.single x 1) ∈ Finsupp.supported R R B) :
    (Finsupp.supported R R A).map f ≤ Finsupp.supported R R B := by
  rw [Finsupp.supported_eq_span_single, Submodule.map_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  exact h x hx

/-- A linear equivalence identifies the supported submodules on `A` and
`B` when it and its inverse carry the respective allowed basis vectors into them. -/
private theorem supported_map_eq_of_basis {R : Type u} [CommRing R] {X Y : Type u}
    (e : (X →₀ R) ≃ₗ[R] (Y →₀ R)) (A : Set X) (B : Set Y)
    (forward : ∀ x ∈ A, e (Finsupp.single x 1) ∈ Finsupp.supported R R B)
    (backward : ∀ y ∈ B, e.symm (Finsupp.single y 1) ∈ Finsupp.supported R R A) :
    (Finsupp.supported R R A).map e.toLinearMap = Finsupp.supported R R B := by
  apply le_antisymm (supported_map_le_of_single e.toLinearMap A B forward)
  have h := Submodule.map_mono (f := e.toLinearMap)
    (supported_map_le_of_single e.symm.toLinearMap B A backward)
  have he : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact e.apply_symm_apply x
  rw [← Submodule.map_comp, he, Submodule.map_id] at h
  exact h

/-- A linear equivalence identifies the supported submodules when its forward
and inverse basis rows vanish outside the respective target support sets. -/
private theorem supported_map_eq_of_coeff_zero {R : Type u} [CommRing R] {X Y : Type u}
    (e : (X →₀ R) ≃ₗ[R] (Y →₀ R)) (f : (Y →₀ R) ≃ₗ[R] (X →₀ R))
    (A : Set X) (B : Set Y) (inverse : e.symm = f)
    (forward : ∀ x ∈ A, ∀ y ∉ B, e (Finsupp.single x 1) y = 0)
    (backward : ∀ y ∈ B, ∀ x ∉ A, f (Finsupp.single y 1) x = 0) :
    (Finsupp.supported R R A).map e.toLinearMap = Finsupp.supported R R B := by
  apply supported_map_eq_of_basis e A B
  · intro x hx
    exact (Finsupp.mem_supported' R _).mpr (forward x hx)
  · intro y hy
    rw [inverse]
    exact (Finsupp.mem_supported' R _).mpr (backward y hy)

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k}

/-- The actual finite tuple comparison is the coefficient row of the
actual tuple of locally varying labels; individual label sets are arbitrary. -/
theorem splittingCarrierIso_onSetTuple_single (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T) (U : T.base.affineOpens)
    {n : ℕ} (j : Fin n → B.SetSort) (γ : ∀ i, c.Label (j i)) :
    (splittingCarrierIso admissible T c c' U).onSetTuple j (Finsupp.single γ 1) =
      Copying.labelCoefficients (tupleLC (fun i => (splittingLabel T c c' (j i) (γ i)).comap
        ⟨U.property.fromSpec, U.property.fromSpec.continuous⟩)) := by
  apply Finsupp.ext
  intro δ
  rw [CarrierIso.onSetTuple_single_coeff]
  calc
    _ = ∏ i, Copying.labelCoefficients
        ((splittingLabel T c c' (j i) (γ i)).comap
          ⟨U.property.fromSpec, U.property.fromSpec.continuous⟩) (δ i) := by
      apply Finset.prod_congr rfl
      intro i _
      exact congrArg (fun a : c'.Label (j i) →₀ Γ(T.base, U.1) => a (δ i))
        (splittingCarrierIso_setIso_single admissible T c c' U (j i) (γ i))
    _ = _ := (labelCoefficients_tupleLC (fun i =>
      (splittingLabel T c c' (j i) (γ i)).comap
        ⟨U.property.fromSpec, U.property.fromSpec.continuous⟩) δ).symm

/-- Original set-operation compatibility derives the full affine free
multilinearization square, including every locally varying copying row. -/
theorem splittingCarrierIso_preservesSetOperations (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T) (U : T.base.affineOpens)
    (hc : c.PreservesOperations) (hc' : c'.PreservesOperations) :
    (splittingCarrierIso admissible T c c' U).PreservesSetOperations
      (B.affineSetOperations T c U) (B.affineSetOperations T c' U) := by
  intro o γ
  rw [splittingCarrierIso_setIso_single, splittingCarrierIso_onSetTuple_single,
    labelCoefficients_map]
  apply congrArg Copying.labelCoefficients
  apply LocallyConstant.ext
  intro p
  exact splittingLabel_preservesOperations c c' hc hc' o γ (U.property.fromSpec p)

/-- Actual splitting comparisons have the inverse tuple comparison. -/
theorem splittingCarrierIso_onSetTuple_inverse (admissible : B.HasAdmissibleCarriers)
    (T : CoGrothendieck F) (c c' : CommonSplittingChart B T) (U : T.base.affineOpens)
    {n : ℕ} (j : Fin n → B.SetSort) :
    ((splittingCarrierIso admissible T c c' U).onSetTuple j).symm =
      (splittingCarrierIso admissible T c' c U).onSetTuple j := by
  let h := splittingCarrierIso admissible T c c' U
  let h' := splittingCarrierIso admissible T c' c U
  have hs (s : B.SetSort) : (h.setIso s).symm = h'.setIso s :=
    linearEquiv_symm_eq_of_trans (h.setIso s) (h'.setIso s)
      ((splittingCarrierIso_onType_trans admissible T c c' c U (.freeSet s)).trans
        (splittingCarrierIso_onType_self admissible T c U (.freeSet s)))
  change (h.onSetTuple j).symm = h'.onSetTuple j
  rw [← h.onSetTuple_symm]
  simp only [CarrierIso.onSetTuple, CarrierIso.symm, hs]

/-- The tuple row of an originally allowed input has zero coefficient at
all target tuples outside the original allowed-input subsheaf. -/
theorem splittingCarrierIso_allowed_row_zero (P : StackQuantityProblem B)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c c' : CommonSplittingChart B T) (U : T.base.affineOpens)
    (d : CommonLawSplittingChart P T c) (d' : CommonLawSplittingChart P T c')
    (hd : d.PreservesInputs) (hd' : d'.PreservesInputs) (l : P.laws.Law)
    (γ : ∀ i, c.Label ((P.laws.inputs l).setType i)) (hγ : γ ∈ d.allowedLabels l)
    (δ : ∀ i, c'.Label ((P.laws.inputs l).setType i)) (hδ : δ ∉ d'.allowedLabels l) :
    (splittingCarrierIso admissible T c c' U).onSetTuple ((P.laws.inputs l).setType)
      (Finsupp.single γ 1) δ = 0 := by
  rw [splittingCarrierIso_onSetTuple_single, Copying.labelCoefficients_apply]
  apply Copying.labelIdempotent_eq_zero
  rintro ⟨p, hp⟩
  apply hδ
  have ha := splittingLabel_preservesAllowed P c c' d d' hd hd' l γ hγ (U.property.fromSpec p)
  exact hp ▸ ha

-- Keep the actual tensor/free-coordinate constructors behind their public
-- computation lemmas when specializing the small supported-module diagram.
attribute [local irreducible] splittingCarrierIso CarrierIso.onSetTuple

/-- Original allowed-input subsheaf comparisons derive equality of the
ordinary admissible tuple submodules. No relation-preservation certificate
for the affine carrier map is added to the original problem. -/
theorem splittingCarrierIso_preservesAllowedTuples (P : StackQuantityProblem B)
    (admissible : B.HasAdmissibleCarriers) (T : CoGrothendieck F)
    (c c' : CommonSplittingChart B T) (U : T.base.affineOpens)
    (d : CommonLawSplittingChart P T c) (d' : CommonLawSplittingChart P T c')
    (hd : d.PreservesInputs) (hd' : d'.PreservesInputs) (l : P.laws.Law) :
    (splittingCarrierIso admissible T c c' U).PreservesAllowedTuples
      ((P.laws.inputs l).setType) (d.allowedLabels l) (d'.allowedLabels l) := by
  change (admissibleTupleModule (R := Γ(T.base, U.1)) _ (d.allowedLabels l)).map
      ((splittingCarrierIso admissible T c c' U).onSetTuple ((P.laws.inputs l).setType)).toLinearMap =
        admissibleTupleModule _ (d'.allowedLabels l)
  rw [admissibleTupleModule_eq_supported, admissibleTupleModule_eq_supported]
  exact supported_map_eq_of_coeff_zero
    ((splittingCarrierIso admissible T c c' U).onSetTuple ((P.laws.inputs l).setType))
    ((splittingCarrierIso admissible T c' c U).onSetTuple ((P.laws.inputs l).setType))
    (d.allowedLabels l) (d'.allowedLabels l)
    (splittingCarrierIso_onSetTuple_inverse admissible T c c' U ((P.laws.inputs l).setType))
    (splittingCarrierIso_allowed_row_zero P admissible T c c' U d d' hd hd' l)
    (splittingCarrierIso_allowed_row_zero P admissible T c' c U d' d hd' hd l)

variable (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original all-coefficient Law ideal in actual affine quantity
coordinates is independent of an actual valid set/input splitting. Ordinary
primitive, copying and allowed-input compatibility are derived above. -/
theorem atlasPieceIdeal_splitting_independent (T : CoGrothendieck F)
    (c c' : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (d' : CommonLawSplittingChart P T c') (U : T.base.affineOpens)
    (hc : c.PreservesOperations) (hc' : c'.PreservesOperations)
    (hd : d.PreservesInputs) (hd' : d'.PreservesInputs) :
    atlasPieceIdeal P valid atlas hA T c d U = atlasPieceIdeal P valid atlas hA T c' d' U := by
  letI := B.affineAlgebra T U
  let C := B.affineCarriers T c U
  let C' := B.affineCarriers T c' U
  let ops := B.affineOperations valid.1 T c U
  let ops' := B.affineOperations valid.1 T c' U
  let setOps := B.affineSetOperations T c U
  let setOps' := B.affineSetOperations T c' U
  let L := P.laws.instantiate C (P.allowedSets T c d U)
  let L' := P.laws.instantiate C' (P.allowedSets T c' d' U)
  let G := fun l => canonicalInputGenerators (C := C) (L.inputs l)
  let G' := fun l => canonicalInputGenerators (C := C') (L'.inputs l)
  let I := residualIdeal ops setOps P.quantities L G
  let I' := residualIdeal ops' setOps' P.quantities L' G'
  let h := splittingCarrierIso valid.1 T c c' U
  let hp := splittingCarrierIso_preserves valid.1 T c c' U
  let φ := quantityCoordinateComparison h ops ops' hp P.quantities
  have hI : I.map φ.toRingHom = I' :=
    residualIdeal_comparison_map_eq h ops ops' hp setOps setOps'
      (splittingCarrierIso_preservesSetOperations valid.1 T c c' U hc hc')
      (splittingCarrierIso_preservesCopying valid.1 T c c' U) P.quantities P.laws
      (P.allowedSets T c d U) (P.allowedSets T c' d' U)
      (fun l => splittingCarrierIso_preservesAllowedTuples P valid.1 T c c' U d d' hd hd' l)
      G G' (fun l => canonicalInputGenerators_spans _) (fun l => canonicalInputGenerators_spans _)
  let f := writtenCoordinateIso P valid atlas hA T c U
  let f' := writtenCoordinateIso P valid atlas hA T c' U
  have hφ : f'.toRingHom.comp φ.toRingHom = f.toRingHom :=
    congrArg AlgHom.toRingHom (splittingCarrierIso_coordinateComparison P valid atlas hA T c c' U)
  unfold atlasPieceIdeal
  change I.map f.toRingHom = I'.map f'.toRingHom
  calc
    _ = I.map (f'.toRingHom.comp φ.toRingHom) := congrArg (Ideal.map · I) hφ.symm
    _ = (I.map φ.toRingHom).map f'.toRingHom := (Ideal.map_map _ _).symm
    _ = _ := congrArg (Ideal.map f'.toRingHom) hI

end SHIGURE.StackQuantities.ResidualIdealTransport
