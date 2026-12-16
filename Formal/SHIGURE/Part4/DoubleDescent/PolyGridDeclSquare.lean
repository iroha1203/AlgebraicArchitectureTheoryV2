import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.PolyGridDeclOverlap
import Formal.SHIGURE.Part4.DoubleDescent.PolyAxisExchange

/-! # Exchange at the two polynomial projections in Theorem 10.6

## Implementation notes

Pull back a whole declaration transition along each projection before
regrouping the overlaps. A comparison of the polynomial models in each
cell alone would omit compatibility with the declaration transitions
in (10.1). The inverse of the base comparison gives the direction
needed by the transposed grid.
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

/-- Compare the two restriction orders of Definition 10.4 along a
chosen family of maps from the actual coefficient overlaps. -/
private def declFace (j : C.I₀ × C.I₀ → C.I₀)
    (f : ∀ z, pullback (C.f z.1) (C.f z.2) ⟶ C.X (j z)) :=
  Functor.isoWhiskerRight
    (NatIso.pi'
      (F := Functor.pi' fun z : C.I₀ × C.I₀ =>
        Pi.eval (fun i => Whole r b (C.X i) U) (j z) ⋙
          (wholeContext r b (C.X (j z))).compare K ⋙
          ((wholeContext r b (C.X (j z))).valid K).ι ⋙ (baseChange r b K (f z)).apply)
      (G := Functor.pi' fun z : C.I₀ × C.I₀ =>
        Pi.eval (fun i => Whole r b (C.X i) U) (j z) ⋙
          sheafPolynomialModelPullback (f z) ⋙
          (wholeContext r b (pullback (C.f z.1) (C.f z.2))).compare K ⋙
          ((wholeContext r b (pullback (C.f z.1) (C.f z.2))).valid K).ι)
      (fun z => Functor.isoWhiskerLeft (Pi.eval (fun i => Whole r b (C.X i) U) (j z))
        (baseCompareIso r b K (f z)).symm))
    (groupOverlaps C r b K)

/-- The source face of the declaration comparison, with its overlap identification. -/
private def declSrc :
    declChart C r b K ⋙ (vertical C r b K).ι ⋙ (grid C r b K).transpose.left.apply ≅
      source C r b U ⋙ declOverlap C r b K :=
  declFace C r b K Prod.fst fun z => pullback.fst (C.f z.1) (C.f z.2)

/-- The target face of the declaration comparison, with its overlap identification. -/
private def declTgt :
    declChart C r b K ⋙ (vertical C r b K).ι ⋙ (grid C r b K).transpose.right.apply ≅
      target C r b U ⋙ declOverlap C r b K :=
  declFace C r b K Prod.snd fun z => pullback.snd (C.f z.1) (C.f z.2)

/-- For the declaration step of Theorem 10.6, insert the standard
comparisons of (10.1) for both projections of each fppf overlap. -/
def declSquare : Transition.Change (source C r b U) (target C r b U)
    ((vertical C r b K).ι ⋙ (grid C r b K).transpose.left.apply)
    ((vertical C r b K).ι ⋙ (grid C r b K).transpose.right.apply)
    (declChart C r b K) (declOverlap C r b K) :=
  ⟨declSrc C r b K, declTgt C r b K⟩

end SHIGURE.PolyGrid
