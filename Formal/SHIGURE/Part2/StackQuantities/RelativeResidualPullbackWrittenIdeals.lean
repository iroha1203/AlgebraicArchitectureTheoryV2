import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPrimitivePullback

/-! # Original written residual ideals under structural pullback -/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualPullbackWrittenIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualComparisons ResidualCharts ResidualTransport ResidualPullbackCarriers
open ResidualInputPullback ResidualPrimitivePullback
open scoped TensorProduct Classical
universe u
/-- Converting retained tuple coefficients to tensor factors and back with
identity factor maps gives the identity tuple comparison. -/
private theorem retainedTupleIso_refl {R : Type u} [CommRing R]
    {ι : Type*} [Fintype ι] (X : ι → Type u) :
    ((PiTensorProduct.ofFinsuppEquiv' (R := R) (κ := X)).symm.trans
      (PiTensorProduct.congr (fun i => LinearEquiv.refl R (X i →₀ R)))).trans
        PiTensorProduct.ofFinsuppEquiv' = LinearEquiv.refl R _ := by
  have he : PiTensorProduct.congr (fun i => LinearEquiv.refl R (X i →₀ R)) =
      LinearEquiv.refl R _ := by
    apply LinearEquiv.toLinearMap_injective
    exact PiTensorProduct.map_id
  rewrite [he, LinearEquiv.trans_refl, LinearEquiv.symm_trans_self]
  rfl

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)

/-- Pulling the original splitting retains every tuple of named labels. -/
theorem affinePullbackCarrierIso_onSetTuple {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) {n : ℕ} (j : Fin n → B.SetSort) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    (affinePullbackCarrierIso valid.1 f c U V inside).onSetTuple j =
      LinearEquiv.refl Γ(T'.base, V.1) _ := by
  exact retainedTupleIso_refl (fun i => c.Label (j i))

/-- The original set-operation rows are preserved by coefficient pullback. -/
theorem affinePullbackCarrierIso_preservesSetOperations {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    (affinePullbackCarrierIso valid.1 f c U V inside).PreservesSetOperations
      ((B.affineSetOperations T c U).baseChange Γ(T'.base, V.1))
      (B.affineSetOperations T' (pullbackCommonChart valid.1 f c) V) := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  change ∀ o γ, Finsupp.single (c.setMap o γ) (1 : Γ(T'.base, V.1)) =
    Finsupp.lmapDomain Γ(T'.base, V.1) Γ(T'.base, V.1) (c.setMap o)
      ((affinePullbackCarrierIso valid.1 f c U V inside).onSetTuple (fun i => B.setSignature.input o i)
        (Finsupp.single γ 1))
  intro o γ
  rewrite [affinePullbackCarrierIso_onSetTuple P valid f c U V inside]
  change Finsupp.single (c.setMap o γ) 1 = Finsupp.mapDomain (c.setMap o) (Finsupp.single γ 1)
  exact Finsupp.mapDomain_single.symm

/-- The prescribed original subset is retained under scalar extension. -/
theorem affinePullbackCarrierIso_preservesAllowedTuples {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) (l : P.laws.Law) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    (affinePullbackCarrierIso valid.1 f c U V inside).PreservesAllowedTuples
      ((P.laws.inputs l).setType) (d.allowedLabels l)
      ((pullbackCommonLawChart P valid.1 f c d).allowedLabels l) := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  change (admissibleTupleModule (R := Γ(T'.base, V.1)) _ (d.allowedLabels l)).map
    ((affinePullbackCarrierIso valid.1 f c U V inside).onSetTuple ((P.laws.inputs l).setType)).toLinearMap = _
  rewrite [affinePullbackCarrierIso_onSetTuple P valid f c U V inside]
  exact Submodule.map_id _

/-- Named state rows retain their copying equations after pullback. -/
theorem affinePullbackCarrierIso_preservesCopying {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
    (affinePullbackCarrierIso valid.1 f c U V inside).PreservesCopying := by
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  change ∀ j (x : c.Label j), Copying.IsCopyRow (Finsupp.single x (1 : Γ(T'.base, V.1)))
  intro j x
  exact Copying.isCopyRow_stateBasis (R := Γ(T'.base, V.1)) x

/-- The written coordinate map retains the original typed cokernels and
compares them through the constructed original primitive pullback. -/
def affineWrittenCoordinatePullback {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    SymmetricAlgebra Γ(T.base, U.1) (quantityModule (B.affineOperations valid.1 T c U) P.quantities) →+*
      SymmetricAlgebra Γ(T'.base, V.1)
        (quantityModule (B.affineOperations valid.1 T' (pullbackCommonChart valid.1 f c) V) P.quantities) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T'.base, V.1) :=
    affineAlgebra_pullbackTower valid.2.2.2.2.1 f U V inside
  exact (quantityCoordinateComparison (affinePullbackCarrierIso valid.1 f c U V inside)
    ((B.affineOperations valid.1 T c U).baseChange Γ(T'.base, V.1))
    (B.affineOperations valid.1 T' (pullbackCommonChart valid.1 f c) V)
    (affinePullbackCarrierIso_preserves valid.1 valid.2.1 valid.2.2.2.2.1 f c U V inside)
      P.quantities).toRingHom.comp
    (quantityBaseChangeMap (B.affineOperations valid.1 T c U) P.quantities Γ(T'.base, V.1))

/-- Arbitrary coefficient pullback carries the original written Law ideal
to its actual image ideal in the pulled original coordinates. -/
theorem writtenResidualIdeal_pullback {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U : T.base.affineOpens) (V : T'.base.affineOpens)
    (inside : V.1 ≤ f.base ⁻¹ᵁ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    let c' := pullbackCommonChart valid.1 f c
    let d' := pullbackCommonLawChart P valid.1 f c d
    let L := P.laws.instantiate (B.affineCarriers T c U) (P.allowedSets T c d U)
    let L' := P.laws.instantiate (B.affineCarriers T' c' V) (P.allowedSets T' c' d' V)
    (residualIdeal (B.affineOperations valid.1 T c U) (B.affineSetOperations T c U)
      P.quantities L (fun l => canonicalInputGenerators (L.inputs l))).map
        (affineWrittenCoordinatePullback P valid f c U V inside) =
    residualIdeal (B.affineOperations valid.1 T' c' V) (B.affineSetOperations T' c' V)
      P.quantities L' (fun l => canonicalInputGenerators (L'.inputs l)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) := (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T'.base, V.1) :=
    affineAlgebra_pullbackTower valid.2.2.2.2.1 f U V inside
  let c' := pullbackCommonChart valid.1 f c
  let d' := pullbackCommonLawChart P valid.1 f c d
  let C := B.affineCarriers T c U
  let C' := B.affineCarriers T' c' V
  let ops := B.affineOperations valid.1 T c U
  let ops' := B.affineOperations valid.1 T' c' V
  let setOps := B.affineSetOperations T c U
  let setOps' := B.affineSetOperations T' c' V
  let L := P.laws.instantiate C (P.allowedSets T c d U)
  let G := fun l => canonicalInputGenerators (C := C) (L.inputs l)
  let h := affinePullbackCarrierIso valid.1 f c U V inside
  let hp := affinePullbackCarrierIso_preserves valid.1 valid.2.1 valid.2.2.2.2.1 f c U V inside
  let φ := quantityCoordinateComparison h (ops.baseChange Γ(T'.base, V.1)) ops' hp P.quantities
  change (residualIdeal ops setOps P.quantities L G).map
    (φ.toRingHom.comp (quantityBaseChangeMap ops P.quantities Γ(T'.base, V.1))) = _
  rewrite [← Ideal.map_map, residualIdeal_baseChange ops setOps P.quantities L G
    (fun l => canonicalInputGenerators_spans _) Γ(T'.base, V.1)]
  exact residualIdeal_comparison_map_eq h (ops.baseChange Γ(T'.base, V.1)) ops' hp
    (setOps.baseChange Γ(T'.base, V.1)) setOps'
    (affinePullbackCarrierIso_preservesSetOperations P valid f c U V inside)
    (affinePullbackCarrierIso_preservesCopying P valid f c U V inside) P.quantities P.laws
    (P.allowedSets T c d U) (P.allowedSets T' c' d' V)
    (fun l => affinePullbackCarrierIso_preservesAllowedTuples P valid f c d U V inside l)
    (fun l => (G l).baseChange Γ(T'.base, V.1))
    (fun l => canonicalInputGenerators (C := C') (P.laws.inputs l))
    (fun l => ResidualGeometry.inputGenerators_baseChange_spans (A := Γ(T'.base, V.1))
      (G l) (canonicalInputGenerators_spans _))
    (fun l => canonicalInputGenerators_spans _)

/-- The written coordinate pullback retains each original quantity application. -/
theorem affineWrittenCoordinatePullback_ι_generator {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) (V : T'.base.affineOpens) (inside : V.1 ≤ f.base ⁻¹ᵁ U.1)
    (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T' V
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      affineWrittenCoordinatePullback P valid f c U V inside
        (SymmetricAlgebra.ι Γ(T.base, U.1) _
          (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x)) =
      SymmetricAlgebra.ι Γ(T'.base, V.1) _
        (quantityGenerator (B.affineOperations valid.1 T' (pullbackCommonChart valid.1 f c) V) P.quantities q
          (affineInputPullback valid.1 f c U V inside
            (P.quantities.type q).generators x)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T' V
  letI : Algebra Γ(T.base, U.1) Γ(T'.base, V.1) :=
    (f.base.appLE U.1 V.1 inside).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T'.base, V.1) :=
    affineAlgebra_pullbackTower valid.2.2.2.2.1 f U V inside
  let C := B.affineCarriers T c U
  let ops := B.affineOperations valid.1 T c U
  let ops' := B.affineOperations valid.1 T' (pullbackCommonChart valid.1 f c) V
  let h := affinePullbackCarrierIso valid.1 f c U V inside
  let hp := affinePullbackCarrierIso_preserves valid.1 valid.2.1 valid.2.2.2.2.1 f c U V inside
  let φ := quantityCoordinateComparison h (ops.baseChange Γ(T'.base, V.1)) ops' hp P.quantities
  change ∀ x : (P.quantities.type q).generators.interpret C,
    φ (quantityBaseChangeMap ops P.quantities Γ(T'.base, V.1)
      (SymmetricAlgebra.ι Γ(T.base, U.1) _ (quantityGenerator ops P.quantities q x))) =
    SymmetricAlgebra.ι Γ(T'.base, V.1) _ (quantityGenerator ops' P.quantities q
      (affineInputPullback valid.1 f c U V inside
        (P.quantities.type q).generators x))
  intro x
  rw [ResidualGeometry.quantityBaseChangeMap_ι]
  change φ (SymmetricAlgebra.ι Γ(T'.base, V.1) _
    (ResidualGeometry.quantityModuleBaseChangeEquiv ops P.quantities Γ(T'.base, V.1)
      (1 ⊗ₜ[Γ(T.base, U.1)] DFinsupp.single q
        (((P.quantities.type q).differential.eval ops).range.mkQ x)))) = _
  rw [ResidualGeometry.quantityModuleBaseChangeEquiv_tmul_single,
    QuantityType.baseChangeIso_hom_tmul_mkQ]
  change φ (SymmetricAlgebra.ι Γ(T'.base, V.1) _
    (quantityGenerator (ops.baseChange Γ(T'.base, V.1)) P.quantities q
      (((P.quantities.type q).generators.baseChangeIso C Γ(T'.base, V.1)).hom
        (1 ⊗ₜ[Γ(T.base, U.1)] x)))) = _
  rw [quantityCoordinateComparison_ι, quantityComparison_generator]
  congr 2
  exact LinearMap.congr_fun (affinePullbackCarrierIso_inputUnit valid.1 f c U V inside
    (P.quantities.type q).generators) x

end SHIGURE.StackQuantities.ResidualPullbackWrittenIdeals
