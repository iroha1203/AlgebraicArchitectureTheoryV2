import Formal.SHIGURE.Part2.StackQuantities.RelativeResidualCharts

/-! # Original formal residual quotient coordinates

Every spanning presentation of the written inputs gives the actual affine
atlas quotient, through the original quantity-module coordinate comparison.
-/

noncomputable section

namespace SHIGURE.StackQuantities.ResidualGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent ResidualCharts

universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The original written quotient is the actual atlas-piece affine quotient,
for any genuinely spanning presentation of its Law inputs. -/
def formalQuotientCoordinates
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    let C := B.affineCarriers T c U
    let L := P.laws.instantiate C (P.allowedSets T c d U)
    ∀ (G : ∀ l, InputGenerators C (L.inputs l)), (∀ l, (G l).Spans) →
      (SymmetricAlgebra Γ(T.base, U.1)
        (quantityModule (B.affineOperations valid.1 T c U) P.quantities) ⧸
          residualIdeal (B.affineOperations valid.1 T c U) (B.affineSetOperations T c U)
            P.quantities L G) ≃ₐ[Γ(T.base, U.1)]
        (AffineSymmetricAlgebra P valid atlas hA T U ⧸ atlasPieceIdeal P valid atlas hA T c d U) := by
  letI := B.affineAlgebra T U
  dsimp only
  intro G spans
  exact Ideal.quotientEquivAlg _ _ (writtenCoordinateIso P valid atlas hA T c U)
    (atlasPieceIdeal_generators_independent P valid atlas hA T c d U G spans).symm

/-- The quotient coordinate comparison sends each original class to the class
of its actual written-coordinate image. -/
theorem formalQuotientCoordinates_mk
    (T : CoGrothendieck F) (c : CommonSplittingChart B T)
    (d : CommonLawSplittingChart P T c) (U : T.base.affineOpens) :
    letI := B.affineAlgebra T U
    let C := B.affineCarriers T c U
    let L := P.laws.instantiate C (P.allowedSets T c d U)
    ∀ (G : ∀ l, InputGenerators C (L.inputs l)) (spans : ∀ l, (G l).Spans)
      (x : SymmetricAlgebra Γ(T.base, U.1)
        (quantityModule (B.affineOperations valid.1 T c U) P.quantities)),
      formalQuotientCoordinates P valid atlas hA T c d U G spans
        (Ideal.Quotient.mkₐ Γ(T.base, U.1) _ x) =
      Ideal.Quotient.mkₐ Γ(T.base, U.1) (atlasPieceIdeal P valid atlas hA T c d U)
        (writtenCoordinateIso P valid atlas hA T c U x) := by
  letI := B.affineAlgebra T U
  dsimp only
  intro G spans x
  rfl

end SHIGURE.StackQuantities.ResidualGeometry
