import Formal.SHIGURE.Part4.DoubleDescent.PolyGridTests

/-! # Coefficient descent on polynomial declaration pieces in Theorem 10.6 -/

noncomputable section
namespace SHIGURE.PolyGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent PolynomialRealizations
  DeclarationContext.Selected PolySupport PolyBridge WholeContext.Presentation
open CoeffPairs.Nerve (DiagramRestriction)
universe u v w t a b' c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  (r : P.signature.SortType → ℕ) (b : SheafPolynomialDegreeBounds P.signature)
  (K : DeclarationCover U)

/-- Effective coefficient descent on any one piece at the given ranks and degrees. -/
theorem piece_equiv (V : DeclarationContext P) :
    (CoeffPairs.Nerve.compare (diagram r b V) C.f).IsEquivalence := by
  letI : (CoeffPairs.comparison (diagram r b V) C.f).IsEquivalence :=
    PolyCover.comparisonIsEquivalence _ _ _ C
  exact CoeffPairs.Nerve.compare_isEquivalence _ _

/-- The coefficient comparison on all declaration pieces. -/
def coeffChart : (wholeContext r b S).Charts K ⥤ (horizontal C r b K).FullSubcategory :=
  Transition.Family.chart (fun i => source C r b (K.piece i))
    (fun i => target C r b (K.piece i))
    (fun i => CoeffPairs.Nerve.valid (diagram r b (K.piece i)) C.f)
    (fun i => CoeffPairs.Nerve.compare (diagram r b (K.piece i)) C.f)

/-- Simultaneous effectivity and recovery of every compatible linear arrow. -/
theorem coeffChart_equiv : (coeffChart C r b K).IsEquivalence :=
  Transition.Family.chart_isEquivalence _ _ _ _ (fun i => piece_equiv C r b (K.piece i))

/-- On declaration intersections retain the raw transitions when comparing arrows. -/
def coeffOverlap := Transition.Family.overlap
    (fun z => source C r b (intersection K z)) (fun z => target C r b (intersection K z))
    (fun z => CoeffPairs.Nerve.compare (diagram r b (intersection K z)) C.f ⋙
      (CoeffPairs.Nerve.valid (diagram r b (intersection K z)) C.f).ι)

/-- The coefficient comparison remains fully faithful with this target. -/
theorem coeffOverlap_fullyFaithful :
    (coeffOverlap C r b K).Full ∧ (coeffOverlap C r b K).Faithful := by
  apply Transition.Family.overlap_fullyFaithful
  intro z
  letI := piece_equiv C r b (intersection K z)
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.PolyGrid
