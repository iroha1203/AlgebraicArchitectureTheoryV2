import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityModels
import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityScalarEvaluation
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualPieceSourceMaps
import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualNativeIdealSemantics

/-! # The original written Laws and actual chart-source annihilation

The scalar extension of the original quantity maps evaluates the original
written coordinates. The all-coefficient residual theorem then identifies
chart-source annihilation with the original universal Law interpretation.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualChartSemantics
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualPieceSources ResidualAffineIdeals ResidualNativeIdeals ResidualScalarEvaluation
universe u

/-- An actual algebra map to the structure algebra gives its scalar algebra
map on each open, using the original structure morphism. -/
def scalarSectionHom {X : Scheme.{u}} (C : Under X.sheaf)
    (g : C ⟶ Under.mk (𝟙 X.sheaf)) (U : X.Opens) :
    letI : Algebra Γ(X,U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
    C.right.val.obj (op U) →ₐ[Γ(X,U)] Γ(X,U) := by
  letI : Algebra Γ(X,U) (C.right.val.obj (op U)) := (C.hom.val.app (op U)).hom.toAlgebra
  exact { (g.right.val.app (op U)).hom with
    commutes' := fun r => by
      have h := congrArg (fun m : X.sheaf ⟶ X.sheaf => m.val.app (op U) r) (Under.w g)
      exact h }

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- Actual evaluation agrees with the ordinary lift of the original
candidate on every written symmetric-algebra element. -/
theorem quantityScalarLift_written (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    letI := B.affineAlgebra T U
    ∀ z : SymmetricAlgebra Γ(T.base,U.1) (quantityModule (B.affineOperations valid.1 T c U) P.quantities),
      (quantityScalarLift P valid atlas hA T q).right.val.app (op U.1)
        (SymmetricAlgebraSheaf.affineSectionIso ((P.quantitySheaf valid atlas hA).module T)
          (P.quantitySheaf_quasiCoherent valid atlas hA T) U
          (writtenCoordinateIso P valid atlas hA T c U z)) =
      SymmetricAlgebra.lift (originalCandidateOnChart P valid T c U q) z := by
  letI := B.affineAlgebra T U
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let qc : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let C := SymmetricAlgebraSheaf.algebra E
  letI : Algebra Γ(T.base,U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
  let e := (scalarSectionHom C (quantityScalarLift P valid atlas hA T q) U.1).comp
    ((SymmetricAlgebraSheaf.affineSectionIso E qc U).toAlgHom.comp
      (writtenCoordinateIso P valid atlas hA T c U).toAlgHom)
  have h : e = SymmetricAlgebra.lift (originalCandidateOnChart P valid T c U q) := by
    apply SymmetricAlgebra.algHom_ext
    ext z
    change (quantityScalarLift P valid atlas hA T q).right.val.app (op U.1)
      (SymmetricAlgebraSheaf.affineSectionIso E qc U
        (writtenCoordinateIso P valid atlas hA T c U (SymmetricAlgebra.ι _ _ z))) = _
    rewrite [writtenCoordinateIso_ι]
    exact (quantityScalarLift_affine_ι P valid atlas hA T c U q z).trans
      (SymmetricAlgebra.lift_ι_apply (originalCandidateOnChart P valid T c U q) z).symm
  exact fun z => congrArg (fun f => f z) h

/-- The original all-coefficient ideal is killed by actual scalar
valuation exactly when the original Law holds universally. -/
theorem atlasPieceIdeal_le_ker_iff (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    letI := B.affineAlgebra T U
    let E := (P.quantitySheaf valid atlas hA).module T
    let qc := P.quantitySheaf_quasiCoherent valid atlas hA T
    letI : Algebra Γ(T.base,U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
      ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
    atlasPieceIdeal P valid atlas hA T c d U ≤ RingHom.ker
      (((quantityScalarLift P valid atlas hA T q).right.val.app (op U.1)).hom.comp
        (SymmetricAlgebraSheaf.affineSectionIso E qc U).toRingHom) ↔
      (P.laws.instantiate (B.affineCarriers T c U) (P.allowedSets T c d U)).UniversallyHolds
        (B.affineOperations valid.1 T c U) (B.affineSetOperations T c U) P.quantities
        (originalCandidateOnChart P valid T c U q) := by
  letI := B.affineAlgebra T U
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  letI : Algebra Γ(T.base,U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  let C := B.affineCarriers T c U
  let L := P.laws.instantiate C (P.allowedSets T c d U)
  let G := fun l => canonicalInputGenerators (C := C) (L.inputs l)
  have h := universallyHolds_iff_residualIdeal_le_ker (B.affineOperations valid.1 T c U)
    (B.affineSetOperations T c U) P.quantities L G (fun l => canonicalInputGenerators_spans _)
    (originalCandidateOnChart P valid T c U q)
  dsimp only
  unfold atlasPieceIdeal
  rewrite [Ideal.map_le_iff_le_comap]
  have hh : RingHom.comp
      (((quantityScalarLift P valid atlas hA T q).right.val.app (op U.1)).hom.comp
        (SymmetricAlgebraSheaf.affineSectionIso ((P.quantitySheaf valid atlas hA).module T)
          (P.quantitySheaf_quasiCoherent valid atlas hA T) U).toRingHom)
      (writtenCoordinateIso P valid atlas hA T c U).toRingHom =
        (SymmetricAlgebra.lift (originalCandidateOnChart P valid T c U q)).toRingHom := by
    apply RingHom.ext
    intro z
    exact quantityScalarLift_written P valid atlas hA T c U q z
  rewrite [RingHom.comap_ker, hh]
  exact h.symm

/-- The constructed chart source is annihilated precisely when every
actual affine chart has the original all-coefficient Law interpretation. -/
theorem chartInclusion_scalarLift_eq_zero_iff (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (d : CommonLawSplittingChart P T c)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    chartInclusion P valid atlas hA T c d ≫ (algebraUnderlyingFunctor T.base).map
      (quantityScalarLift P valid atlas hA T q) = 0 ↔
    ∀ U : T.base.affineOpens,
      letI := B.affineAlgebra T U
      (P.laws.instantiate (B.affineCarriers T c U) (P.allowedSets T c d U)).UniversallyHolds
        (B.affineOperations valid.1 T c U) (B.affineSetOperations T c U) P.quantities
        (originalCandidateOnChart P valid T c U q) := by
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  let qc : IsQuasiCoherentModule E := P.quantitySheaf_quasiCoherent valid atlas hA T
  let I := fun U => atlasPieceIdeal P valid atlas hA T c d U
  have natural : ∀ (U V : T.base.affineOpens) (inside : V.1 ≤ U.1),
      (I U).map ((SymmetricAlgebraSheaf.presheaf E).map (homOfLE inside).op).hom = I V :=
    atlasPieceIdeal_restriction P valid atlas hA T c d
  change nativeIdealInclusion E qc I natural ≫ (algebraUnderlyingFunctor T.base).map
    (quantityScalarLift P valid atlas hA T q) = 0 ↔ _
  rewrite [nativeIdealInclusion_comp_eq_zero_iff]
  exact forall_congr' fun U => atlasPieceIdeal_le_ker_iff P valid atlas hA T c d U q

/-- The independent original Laws are exactly annihilation of the actual
chart sources after every further test and every valid common splitting. -/
theorem originalLawsHold_iff_chartInclusion_scalarLift_eq_zero (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    OriginalLawsHold P valid T q ↔
      ∀ (T' : CoGrothendieck F) (f : T' ⟶ T) (c : CommonSplittingChart B T')
        (d : CommonLawSplittingChart P T' c), c.PreservesOperations → d.PreservesInputs →
        chartInclusion P valid atlas hA T' c d ≫ (algebraUnderlyingFunctor T'.base).map
          (quantityScalarLift P valid atlas hA T' (restrictOriginalQuantities P valid f q)) = 0 := by
  constructor
  · intro h T' f c d hc hd
    apply (chartInclusion_scalarLift_eq_zero_iff P valid atlas hA T' c d _).mpr
    intro U
    exact h T' f c d U hc hd
  · intro h T' f c d U hc hd
    exact (chartInclusion_scalarLift_eq_zero_iff P valid atlas hA T' c d _).mp
      (h T' f c d hc hd) U

end SHIGURE.StackQuantities.ResidualChartSemantics
