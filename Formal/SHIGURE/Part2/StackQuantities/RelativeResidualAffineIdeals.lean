import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualAffineRestriction

/-! # Affine restriction of the original written Law ideal

The original coefficient ideal is transported by the actual quantity
restriction. These comparisons are on the original atlas and its open
subschemes; later arbitrary tests retain the pullback of this source module.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualAffineIdeals
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent
open ResidualComparisons ResidualCharts ResidualTransport ResidualLocalization
open ResidualAffineRestriction
open scoped TensorProduct Classical
universe u v

/-- Passing from tuple coefficients to tensor factors and back, with identity maps on
each factor, gives the identity on tuple coefficients. -/
private theorem tupleLinearEquiv_refl {R : Type u} [CommRing R]
    {ι : Type v} [Fintype ι] (X : ι → Type u) :
    ((PiTensorProduct.ofFinsuppEquiv' (R := R) (κ := X)).symm.trans
      (PiTensorProduct.congr (fun i => LinearEquiv.refl R (X i →₀ R)))).trans
        PiTensorProduct.ofFinsuppEquiv' = LinearEquiv.refl R _ := by
  have he : PiTensorProduct.congr (fun i => LinearEquiv.refl R (X i →₀ R)) =
      LinearEquiv.refl R _ := by
    apply LinearEquiv.toLinearMap_injective
    exact PiTensorProduct.map_id
  rw [he, LinearEquiv.trans_refl, LinearEquiv.symm_trans_self]

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)

/-- Affine restriction in a fixed splitting acts as the identity on tuples of
retained set labels after extending coefficients to the smaller open. -/
theorem affineRestrictionCarrierIso_onSetTuple (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1)
    {n : ℕ} (j : Fin n → B.SetSort) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (affineRestrictionCarrierIso P valid T c U V inside).onSetTuple j = LinearEquiv.refl Γ(T.base, V.1) _ := by
  exact tupleLinearEquiv_refl (fun i => c.Label (j i))

/-- The carrier comparison from a larger affine open to a smaller one preserves
the set operations given by the fixed splitting labels. -/
theorem affineRestrictionCarrierIso_preservesSetOperations (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (affineRestrictionCarrierIso P valid T c U V inside).PreservesSetOperations
      ((B.affineSetOperations T c U).baseChange Γ(T.base, V.1))
      (B.affineSetOperations T c V) := by
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  change ∀ o γ, Finsupp.single (c.setMap o γ) (1 : Γ(T.base, V.1)) =
    Finsupp.lmapDomain Γ(T.base, V.1) Γ(T.base, V.1) (c.setMap o)
      ((affineRestrictionCarrierIso P valid T c U V inside).onSetTuple (fun i => B.setSignature.input o i)
        (Finsupp.single γ 1))
  intro o γ
  rw [affineRestrictionCarrierIso_onSetTuple]
  change Finsupp.single (c.setMap o γ) 1 = Finsupp.mapDomain (c.setMap o) (Finsupp.single γ 1)
  exact Finsupp.mapDomain_single.symm

/-- The affine restriction comparison carries the coefficient submodule of
allowed tuples onto the same allowed-label submodule over the smaller open. -/
theorem affineRestrictionCarrierIso_preservesAllowedTuples (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) (l : P.laws.Law) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (affineRestrictionCarrierIso P valid T c U V inside).PreservesAllowedTuples
      ((P.laws.inputs l).setType) (d.allowedLabels l) (d.allowedLabels l) := by
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  change (admissibleTupleModule (R := Γ(T.base, V.1)) _ (d.allowedLabels l)).map
      ((affineRestrictionCarrierIso P valid T c U V inside).onSetTuple ((P.laws.inputs l).setType)).toLinearMap = _
  rw [affineRestrictionCarrierIso_onSetTuple]
  exact Submodule.map_id _

/-- Each retained label basis vector under affine restriction satisfies the
copying equations over the smaller open. -/
theorem affineRestrictionCarrierIso_preservesCopying (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
      (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
    (affineRestrictionCarrierIso P valid T c U V inside).PreservesCopying := by
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  change ∀ j (x : c.Label j), Copying.IsCopyRow (Finsupp.single x (1 : Γ(T.base, V.1)))
  intro j x
  exact Copying.isCopyRow_stateBasis (R := Γ(T.base, V.1)) x

/-- The concrete written coordinate restriction, retaining the original
quantity cokernels before and after scalar extension. -/
def affineWrittenCoordinateMap (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    SymmetricAlgebra Γ(T.base, U.1)
      (quantityModule (B.affineOperations valid.1 T c U) P.quantities) →+*
    SymmetricAlgebra Γ(T.base, V.1)
      (quantityModule (B.affineOperations valid.1 T c V) P.quantities) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T.base, V.1) := affineAlgebra_restrictionTower (B := B) T U V inside
  exact (quantityCoordinateComparison (affineRestrictionCarrierIso P valid T c U V inside)
      ((B.affineOperations valid.1 T c U).baseChange Γ(T.base, V.1))
      (B.affineOperations valid.1 T c V) (affineRestrictionCarrierIso_preserves P valid T c U V inside)
      P.quantities).toRingHom.comp
    (quantityBaseChangeMap (B.affineOperations valid.1 T c U) P.quantities Γ(T.base, V.1))

/-- The image of the written Law ideal under coordinate restriction from `U`
to `V` is the written Law ideal on `V`, using canonical input generators. -/
theorem writtenResidualIdeal_restriction (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    let L := P.laws.instantiate (B.affineCarriers T c U) (P.allowedSets T c d U)
    let L' := P.laws.instantiate (B.affineCarriers T c V) (P.allowedSets T c d V)
    (residualIdeal (B.affineOperations valid.1 T c U) (B.affineSetOperations T c U)
      P.quantities L (fun l => canonicalInputGenerators (L.inputs l))).map
        (affineWrittenCoordinateMap P valid T c U V inside) =
    residualIdeal (B.affineOperations valid.1 T c V) (B.affineSetOperations T c V)
      P.quantities L' (fun l => canonicalInputGenerators (L'.inputs l)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T.base, V.1) :=
    affineAlgebra_restrictionTower (B := B) T U V inside
  let C := B.affineCarriers T c U
  let C' := B.affineCarriers T c V
  let ops := B.affineOperations valid.1 T c U
  let ops' := B.affineOperations valid.1 T c V
  let setOps := B.affineSetOperations T c U
  let setOps' := B.affineSetOperations T c V
  let L := P.laws.instantiate C (P.allowedSets T c d U)
  let G := fun l => canonicalInputGenerators (C := C) (L.inputs l)
  let h := affineRestrictionCarrierIso P valid T c U V inside
  let hp := affineRestrictionCarrierIso_preserves P valid T c U V inside
  let φ := quantityCoordinateComparison h (ops.baseChange Γ(T.base, V.1)) ops' hp P.quantities
  change (residualIdeal ops setOps P.quantities L G).map
      (φ.toRingHom.comp (quantityBaseChangeMap ops P.quantities Γ(T.base, V.1))) = _
  rw [← Ideal.map_map, residualIdeal_baseChange ops setOps P.quantities L G
    (fun l => canonicalInputGenerators_spans _) Γ(T.base, V.1)]
  exact residualIdeal_comparison_map_eq h (ops.baseChange Γ(T.base, V.1)) ops' hp
    (setOps.baseChange Γ(T.base, V.1)) setOps'
    (affineRestrictionCarrierIso_preservesSetOperations P valid T c U V inside)
    (affineRestrictionCarrierIso_preservesCopying P valid T c U V inside) P.quantities P.laws
    (P.allowedSets T c d U) (P.allowedSets T c d V)
    (fun l => affineRestrictionCarrierIso_preservesAllowedTuples P valid T c d U V inside l)
    (fun l => (G l).baseChange Γ(T.base, V.1))
    (fun l => canonicalInputGenerators (C := C') (P.laws.inputs l))
    (fun l => ResidualGeometry.inputGenerators_baseChange_spans (A := Γ(T.base, V.1))
      (G l) (canonicalInputGenerators_spans _))
    (fun l => canonicalInputGenerators_spans _)

/-- Coordinate restriction sends a quantity generator to the generator formed
from the actual affine restriction of its written input. -/
theorem affineWrittenCoordinateMap_ι_generator (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1)
    (q : P.quantities.Quantity) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    ∀ x : (P.quantities.type q).generators.interpret (B.affineCarriers T c U),
      affineWrittenCoordinateMap P valid T c U V inside
        (SymmetricAlgebra.ι Γ(T.base, U.1) _
          (quantityGenerator (B.affineOperations valid.1 T c U) P.quantities q x)) =
      SymmetricAlgebra.ι Γ(T.base, V.1) _
        (quantityGenerator (B.affineOperations valid.1 T c V) P.quantities q
          (affineInputRestriction valid.1 T c U V (homOfLE inside)
            (P.quantities.type q).generators x)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T.base, V.1) :=
    affineAlgebra_restrictionTower (B := B) T U V inside
  let C := B.affineCarriers T c U
  let ops := B.affineOperations valid.1 T c U
  let ops' := B.affineOperations valid.1 T c V
  let h := affineRestrictionCarrierIso P valid T c U V inside
  let hp := affineRestrictionCarrierIso_preserves P valid T c U V inside
  let φ := quantityCoordinateComparison h (ops.baseChange Γ(T.base, V.1)) ops' hp P.quantities
  change ∀ x : (P.quantities.type q).generators.interpret C,
    φ (quantityBaseChangeMap ops P.quantities Γ(T.base, V.1)
      (SymmetricAlgebra.ι Γ(T.base, U.1) _ (quantityGenerator ops P.quantities q x))) =
    SymmetricAlgebra.ι Γ(T.base, V.1) _ (quantityGenerator ops' P.quantities q
      (affineInputRestriction valid.1 T c U V (homOfLE inside)
        (P.quantities.type q).generators x))
  intro x
  rw [ResidualGeometry.quantityBaseChangeMap_ι]
  change φ (SymmetricAlgebra.ι Γ(T.base, V.1) _
    (ResidualGeometry.quantityModuleBaseChangeEquiv ops P.quantities Γ(T.base, V.1)
      (1 ⊗ₜ[Γ(T.base, U.1)] DFinsupp.single q
        (((P.quantities.type q).differential.eval ops).range.mkQ x)))) = _
  rw [ResidualGeometry.quantityModuleBaseChangeEquiv_tmul_single,
    QuantityType.baseChangeIso_hom_tmul_mkQ]
  change φ (SymmetricAlgebra.ι Γ(T.base, V.1) _
    (quantityGenerator (ops.baseChange Γ(T.base, V.1)) P.quantities q
      (((P.quantities.type q).generators.baseChangeIso C Γ(T.base, V.1)).hom
        (1 ⊗ₜ[Γ(T.base, U.1)] x)))) = _
  rw [quantityCoordinateComparison_ι, quantityComparison_generator]
  congr 2
  exact LinearMap.congr_fun (affineRestrictionCarrierIso_inputUnit P valid T c U V inside
    (P.quantities.type q).generators) x

variable (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The coordinate map built from scalar extension agrees with the symmetric
algebra map induced by the actual affine quantity restriction. -/
theorem affineWrittenCoordinateMap_actual (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    affineWrittenCoordinateMap P valid T c U V inside =
      SymmetricAlgebraSheaf.semilinearMap
        (T.base.presheaf.map (homOfLE inside).op).hom
        (affineQuantityRestriction P valid atlas hA T c U V (homOfLE inside)) := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  letI : Algebra Γ(T.base, U.1) Γ(T.base, V.1) :=
    (T.base.presheaf.map (homOfLE inside).op).hom.toAlgebra
  letI : IsScalarTower k Γ(T.base, U.1) Γ(T.base, V.1) :=
    affineAlgebra_restrictionTower (B := B) T U V inside
  let ops := B.affineOperations valid.1 T c U
  let ops' := B.affineOperations valid.1 T c V
  let h := affineRestrictionCarrierIso P valid T c U V inside
  let hp := affineRestrictionCarrierIso_preserves P valid T c U V inside
  let φ := quantityCoordinateComparison h (ops.baseChange Γ(T.base, V.1)) ops' hp P.quantities
  let f := affineWrittenCoordinateMap P valid T c U V inside
  let g := SymmetricAlgebraSheaf.semilinearMap
    (T.base.presheaf.map (homOfLE inside).op).hom
    (affineQuantityRestriction P valid atlas hA T c U V (homOfLE inside))
  change f = g
  apply SymmetricAlgebraSheaf.ringHom_ext
  · intro a
    change φ (quantityBaseChangeMap ops P.quantities Γ(T.base, V.1)
      (algebraMap Γ(T.base, U.1) _ a)) = _
    rw [ResidualGeometry.quantityBaseChangeMap_scalar]
    exact (φ.commutes (algebraMap Γ(T.base, U.1) Γ(T.base, V.1) a)).trans
      (SymmetricAlgebraSheaf.semilinearMap_algebraMap _ _ a).symm
  · intro m
    let f' := f.toAddMonoidHom.comp (SymmetricAlgebra.ι Γ(T.base, U.1) _).toAddMonoidHom
    let g' := g.toAddMonoidHom.comp (SymmetricAlgebra.ι Γ(T.base, U.1) _).toAddMonoidHom
    have he : f' = g' := by
      apply DFinsupp.addHom_ext
      intro q y
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective ((P.quantities.type q).differential.eval ops).range y
      change f (SymmetricAlgebra.ι Γ(T.base, U.1) _ (quantityGenerator ops P.quantities q x)) =
        g (SymmetricAlgebra.ι Γ(T.base, U.1) _ (quantityGenerator ops P.quantities q x))
      rw [affineWrittenCoordinateMap_ι_generator, SymmetricAlgebraSheaf.semilinearMap_ι,
        affineQuantityRestriction_quantityGenerator]
    exact congrArg (fun a => a m) he

/-- Converting written coordinates to quantity-sheaf coordinates commutes with
restriction from the larger affine open to the smaller one. -/
theorem affineWrittenCoordinateMap_coordinateComparison (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    letI := B.affineAlgebra T U
    letI := B.affineAlgebra T V
    (writtenCoordinateIso P valid atlas hA T c V).toRingHom.comp
        (affineWrittenCoordinateMap P valid T c U V inside) =
      ((SymmetricAlgebraSheaf.presheaf ((P.quantitySheaf valid atlas hA).module T)).map
        (homOfLE inside).op).hom.comp
        (writtenCoordinateIso P valid atlas hA T c U).toRingHom := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  rw [affineWrittenCoordinateMap_actual P valid atlas hA T c U V inside]
  apply SymmetricAlgebraSheaf.ringHom_ext
  · intro a
    change writtenCoordinateIso P valid atlas hA T c V
        (SymmetricAlgebraSheaf.semilinearMap _
          (affineQuantityRestriction P valid atlas hA T c U V (homOfLE inside))
          (algebraMap Γ(T.base, U.1) _ a)) =
      (SymmetricAlgebraSheaf.presheaf ((P.quantitySheaf valid atlas hA).module T)).map
        (homOfLE inside).op
        (writtenCoordinateIso P valid atlas hA T c U (algebraMap Γ(T.base, U.1) _ a))
    rw [SymmetricAlgebraSheaf.semilinearMap_algebraMap, AlgEquiv.commutes,
      AlgEquiv.commutes, SymmetricAlgebraSheaf.presheaf_map_algebraMap]
  · intro m
    change writtenCoordinateIso P valid atlas hA T c V
        (SymmetricAlgebraSheaf.semilinearMap _
          (affineQuantityRestriction P valid atlas hA T c U V (homOfLE inside))
          (SymmetricAlgebra.ι Γ(T.base, U.1) _ m)) =
      (SymmetricAlgebraSheaf.presheaf ((P.quantitySheaf valid atlas hA).module T)).map
        (homOfLE inside).op
        (writtenCoordinateIso P valid atlas hA T c U (SymmetricAlgebra.ι Γ(T.base, U.1) _ m))
    rw [SymmetricAlgebraSheaf.semilinearMap_ι, writtenCoordinateIso_ι,
      writtenCoordinateIso_ι, SymmetricAlgebraSheaf.presheaf_map_ι]
    exact congrArg (SymmetricAlgebra.ι Γ(T.base, V.1) _)
      (affineQuantityRestriction_affineEquiv P valid atlas hA T c U V
        (homOfLE inside) m)

/-- The image of the chart Law ideal under the symmetric-algebra presheaf
restriction from `U` to `V` equals the chart Law ideal on `V`. -/
theorem atlasPieceIdeal_restriction (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    (U V : T.base.affineOpens) (inside : V.1 ≤ U.1) :
    (atlasPieceIdeal P valid atlas hA T c d U).map
      ((SymmetricAlgebraSheaf.presheaf ((P.quantitySheaf valid atlas hA).module T)).map
        (homOfLE inside).op).hom =
      atlasPieceIdeal P valid atlas hA T c d V := by
  letI := B.affineAlgebra T U
  letI := B.affineAlgebra T V
  unfold atlasPieceIdeal
  rw [Ideal.map_map,
    ← affineWrittenCoordinateMap_coordinateComparison P valid atlas hA T c U V inside,
    ← Ideal.map_map, writtenResidualIdeal_restriction P valid T c d U V inside]

end SHIGURE.StackQuantities.ResidualAffineIdeals
