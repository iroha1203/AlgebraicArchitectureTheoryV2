import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualOriginalAffineQuotients

/-! # Original written affine coordinates of the actual residual image

The written quantity comparison and actual ambient section comparison
compose before any quotient is taken. The original residual-coefficient
ideal is independent of its spanning input presentation in these coordinates.
-/
noncomputable section
namespace SHIGURE.StackQuantities.ResidualAffineCoordinates
open AlgebraicGeometry CategoryTheory Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
open ResidualCharts ResidualOriginalAffineQuotients ResidualProjectionIdeals ResidualScalarEvaluation
universe u
variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
    {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
    (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The written comparison is the symmetric algebra map of the actual
quantity-section comparison; the generator API determines the whole map. -/
theorem writtenCoordinateIso_eq (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    writtenCoordinateIso P valid atlas hA T c U =
      SHIGURE.symmetricMapEquiv (P.quantitySheafAffineEquiv valid atlas hA T c U) := by
  letI := B.affineAlgebra T U
  have h : (writtenCoordinateIso P valid atlas hA T c U).toAlgHom =
      (SHIGURE.symmetricMapEquiv (P.quantitySheafAffineEquiv valid atlas hA T c U)).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    ext x
    change writtenCoordinateIso P valid atlas hA T c U (SymmetricAlgebra.ι _ _ x) =
      SHIGURE.symmetricMapEquiv (P.quantitySheafAffineEquiv valid atlas hA T c U)
        (SymmetricAlgebra.ι _ _ x)
    rewrite [writtenCoordinateIso_ι, SHIGURE.symmetricMapEquiv_ι]
    rfl
  apply DFunLike.ext
  dsimp only
  intro z
  exact congrArg (fun g => g z) h

/-- Original written quantity coordinates identify the actual affine
ambient algebra, retaining the original structure-algebra scalar maps. -/
def writtenActualCoordinateEquiv (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base,U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    SymmetricAlgebra Γ(T.base,U.1) (quantityModule (B.affineOperations valid.1 T c U) P.quantities) ≃ₐ[Γ(T.base,U.1)]
      C.right.val.obj (op U.1) := by
  letI := B.affineAlgebra T U
  let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
  letI : Algebra Γ(T.base,U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
  exact (writtenCoordinateIso P valid atlas hA T c U).trans (chartAmbientAlgEquiv P valid atlas hA T U)

/-- The actual affine coordinates keep the written map followed by the
original ambient reconstruction, rather than choosing new generators. -/
theorem writtenActualCoordinateEquiv_apply (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base,U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    ∀ z, writtenActualCoordinateEquiv P valid atlas hA T c U z =
      chartAmbientAlgEquiv P valid atlas hA T U (writtenCoordinateIso P valid atlas hA T c U z) := by
  letI := B.affineAlgebra T U
  dsimp only
  intro z
  rfl

/-- The written coordinates have exactly the original actual affine
symmetric-algebra comparison used before taking the Law quotient. -/
theorem writtenActualCoordinateEquiv_actual_apply (T : CoGrothendieck F)
    (c : CommonSplittingChart B T) (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base,U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
    ∀ z, writtenActualCoordinateEquiv P valid atlas hA T c U z =
      (quantityAmbientIso P valid atlas hA T).inv.right.val.app (op U.1)
        (SymmetricAlgebraSheaf.affineSectionIso ((P.quantitySheaf valid atlas hA).module T)
          (P.quantitySheaf_quasiCoherent valid atlas hA T) U
          (SHIGURE.symmetricMapEquiv (P.quantitySheafAffineEquiv valid atlas hA T c U) z)) := by
  letI := B.affineAlgebra T U
  let C := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
  let E : T.base.Modules := (P.quantitySheaf valid atlas hA).module T
  letI : Algebra Γ(T.base,U.1) (C.right.val.obj (op U.1)) := (C.hom.val.app (op U.1)).hom.toAlgebra
  letI : Algebra Γ(T.base,U.1) ((SymmetricAlgebraSheaf.algebra E).right.val.obj (op U.1)) :=
    ((SymmetricAlgebraSheaf.algebra E).hom.val.app (op U.1)).hom.toAlgebra
  dsimp only
  intro z
  rewrite [writtenActualCoordinateEquiv_apply, writtenCoordinateIso_eq]
  exact algebraSectionsAlgEquiv_symm_apply (quantityAmbientIso P valid atlas hA T) U.1 _

/-- Every spanning presentation of the original inputs gives the actual
original projection-image ideal on a valid common splitting chart. -/
theorem originalLawImageIdeal_written (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens)
    (hc : c.PreservesOperations) (hd : d.PreservesInputs) :
    letI := B.affineAlgebra T U
    let C := B.affineCarriers T c U
    let ops := B.affineOperations valid.1 T c U
    let setOps := B.affineSetOperations T c U
    let L := P.laws.instantiate C (P.allowedSets T c d U)
    let A := ((P.symmetricAlgebra valid atlas hA).algebra T).algebraSheaf
    letI : Algebra Γ(T.base,U.1) (A.right.val.obj (op U.1)) := (A.hom.val.app (op U.1)).hom.toAlgebra
    ∀ (G : ∀ l, InputGenerators C (L.inputs l)), (∀ l, (G l).Spans) →
      (residualIdeal ops setOps P.quantities L G).map
        (writtenActualCoordinateEquiv P valid atlas hA T c U).toRingHom =
      originalLawImageIdeal P valid atlas hA T U.1 := by
  letI := B.affineAlgebra T U
  dsimp only
  intro G spans
  have h := congrArg (Ideal.map (chartAmbientRingEquiv P valid atlas hA T U).toRingHom)
    (atlasPieceIdeal_generators_independent P valid atlas hA T c d U G spans)
  calc
    _ = ((residualIdeal (B.affineOperations valid.1 T c U) (B.affineSetOperations T c U)
        P.quantities (P.laws.instantiate (B.affineCarriers T c U) (P.allowedSets T c d U)) G).map
          (writtenCoordinateIso P valid atlas hA T c U).toRingHom).map
            (chartAmbientRingEquiv P valid atlas hA T U).toRingHom := by
              rewrite [Ideal.map_map]
              rfl
    _ = chartImageIdeal P valid atlas hA T c d U := h
    _ = originalLawImageIdeal P valid atlas hA T U.1 :=
      (originalLawImageIdeal_eq_chartImageIdeal P valid atlas hA T c d hc hd U).symm

end SHIGURE.StackQuantities.ResidualAffineCoordinates
