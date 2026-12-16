import Formal.SHIGURE.Part4.DoubleDescent.PolyGridCoeffChart

/-! # The polynomial coefficient comparison at both endpoints of (10.1)

## Implementation notes

Each endpoint of a declaration transition has its own polynomial
signature. Evaluate the family at that endpoint and use the exchange
for its inclusion of the common context. Working in coefficient
transitions retains the mixed square on fiber products, which a
comparison of the underlying bundles alone would forget.
-/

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

/-- Endpoint comparison for (10.1). The given inclusion restricts the
total polynomial operations at their original ranks and degree bounds. -/
private def coeffFace (j : K.Index × K.Index → K.Index)
    (h : ∀ z, intersection K z ≤ K.piece (j z)) :
    coeffChart C r b K ⋙ (horizontal C r b K).ι ⋙ (corner C r b K j h).apply ≅
      (Functor.pi' fun z => Pi.eval (fun i => Whole r b S (K.piece i)) (j z) ⋙
        restriction r b S (h z)) ⋙ coeffOverlap C r b K := by
    refine NatIso.ofComponents (fun A => Transition.isoMk
      (Pi.isoMk fun z => Pi.isoMk fun a => (exchangeAt (C.f a) (h z) (A (j z))).symm) ?_) ?_
    · funext z ab
      exact congrFun ((((diagramCut r b (h z)).compareReductIso C.f).inv.app (A (j z))).comm) ab
    · intro A B g
      apply Transition.hom_ext
      funext z a
      exact (exchange (C.f a) r b (h z)).inv.naturality (g (j z))

/-- The mixed square of Definition 10.4 for total polynomial models on
the given fppf cover, using the second and first declaration projections. -/
def coeffSquare : Transition.Change
    ((wholeContext r b S).source K) ((wholeContext r b S).target K)
    ((horizontal C r b K).ι ⋙ (grid C r b K).left.apply)
    ((horizontal C r b K).ι ⋙ (grid C r b K).right.apply)
    (coeffChart C r b K) (coeffOverlap C r b K) :=
  ⟨coeffFace C r b K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _,
    coeffFace C r b K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _⟩

end SHIGURE.PolyGrid
