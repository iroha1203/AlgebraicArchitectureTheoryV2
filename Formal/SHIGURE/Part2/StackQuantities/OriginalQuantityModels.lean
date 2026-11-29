import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityCore

/-! # Models of the original primitive quantities and Laws

Quantities are maps from their original typed module sheaves to the unit
module. Their restriction uses the given primitive pullback comparison.
Law satisfaction quantifies over all further tests and common splitting
charts, using the original universal interpretation of the written terms.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor Opposite SchemeDescent

universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B)

/-- Restrict original quantity maps along an actual structure arrow, using
the syntax-induced comparison for each original input type. -/
def restrictOriginalQuantities (valid : P.Valid) {T T' : CoGrothendieck F}
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit} (f : T' ⟶ T)
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    OriginalQuantitiesWithValues P T'
      (fun j => carrier_locallySplit_along valid.1 f j (hD j)) (unitModule T'.base) := by
  intro j
  exact (B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1 f hD
    (fun j => carrier_locallySplit_along valid.1 f j (hD j)) (P.quantities.type j)).inv ≫
      (Scheme.Modules.pullback f.base).map (q j) ≫
        (RealizationFamilies.unitModulePullbackIso f.base).hom

variable (valid : P.Valid)

/-- The independent meaning of the original Laws on every further test
and every local common splitting chart. There is no residual-ideal predicate
in this definition, and every coefficient algebra/local input is quantified
inside `UniversallyHolds`. -/
def OriginalLawsHold (T : CoGrothendieck F)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) : Prop :=
  ∀ (T' : CoGrothendieck F) (f : T' ⟶ T) (c : CommonSplittingChart B T')
    (d : CommonLawSplittingChart P T' c) (U : T'.base.affineOpens),
    c.PreservesOperations → d.PreservesInputs →
    letI := B.affineAlgebra T' U
    let L := P.laws.instantiate (B.affineCarriers T' c U) (P.allowedSets T' c d U)
    L.UniversallyHolds (B.affineOperations valid.1 T' c U) (B.affineSetOperations T' c U) P.quantities
      (originalCandidateOnChart P valid T' c U (restrictOriginalQuantities P valid f q))

/-- The original quantity/Law models over a fixed structure. -/
abbrev OriginalModel (T : CoGrothendieck F)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit) :=
  {q : OriginalQuantitiesWithValues P T hD (unitModule T.base) // OriginalLawsHold P valid T q}

end SHIGURE.StackQuantities
