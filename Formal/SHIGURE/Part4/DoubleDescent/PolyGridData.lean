import Formal.SHIGURE.Part4.DoubleDescent.CoeffRestrictionApplications
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeOrders

/-! # The double grid of polynomial models in Definition 10.4

## Implementation notes

Group the coefficient charts by declaration piece. The coefficient
axis uses the first-to-second convention of Part II. Each declaration
transition goes from second to first. Its restriction on coefficient
overlaps uses the two distinct projection exchanges of (10.1).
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

/-- The polynomial models on a coefficient family, with their own ranks and degrees. -/
abbrev Charts (V : DeclarationContext P) := CoeffPairs.Nerve.Charts (diagram r b V) C.X

/-- Polynomial models on the actual double intersections in the coefficient direction. -/
abbrev Overlaps (V : DeclarationContext P) := CoeffPairs.Nerve.Overlaps (diagram r b V) C.f

/-- The first and second projections use the Chapter 7 pullback functors. -/
abbrev source (V : DeclarationContext P) := CoeffPairs.Nerve.source (diagram r b V) C.f

/-- The target of a coefficient transition on a declaration piece. -/
abbrev target (V : DeclarationContext P) := CoeffPairs.Nerve.target (diagram r b V) C.f

/-- Polynomial models in each cell of Definition 10.4. -/
abbrev Cells := ∀ i, Charts C r b (K.piece i)

/-- The overlap family in the coefficient direction. -/
abbrev CoeffOverlaps := ∀ i, Overlaps C r b (K.piece i)

/-- Declaration intersections over the original coefficient charts. -/
abbrev DeclPairs := ∀ z, Charts C r b (intersection K z)

/-- Both kinds of intersections at once. -/
abbrev Corners := ∀ z, Overlaps C r b (intersection K z)

variable (j : K.Index × K.Index → K.Index)
  (h : ∀ z, intersection K z ≤ K.piece (j z))

/-- Restrict each chart at the selected endpoint of a declaration transition. -/
def side : Cells C r b K ⥤ DeclPairs C r b K :=
  Functor.pi' fun z => Pi.eval (fun i => Charts C r b (K.piece i)) (j z) ⋙
    (diagramCut r b (h z)).onCharts C.X

/-- The same declaration restriction over coefficient overlaps. -/
def farSide : CoeffOverlaps C r b K ⥤ Corners C r b K :=
  Functor.pi' fun z => Pi.eval (fun i => Overlaps C r b (K.piece i)) (j z) ⋙
    (diagramCut r b (h z)).onPairs C.f

/-- The exchanges of both projections at the selected endpoint of (10.1). -/
def corner : Transition.Change (Functor.pi fun i => source C r b (K.piece i))
    (Functor.pi fun i => target C r b (K.piece i))
    (Functor.pi fun z => source C r b (intersection K z))
    (Functor.pi fun z => target C r b (intersection K z))
    (side C r b K j h) (farSide C r b K j h) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Charts C r b (K.piece i)) (j z))
      ((diagramCut r b (h z)).reduct C.f).src,
    NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Charts C r b (K.piece i)) (j z))
      ((diagramCut r b (h z)).reduct C.f).tgt⟩

/-- The polynomial realization of the grid in Definition 10.4. -/
def grid : Transition.Grid (Cells C r b K) (CoeffOverlaps C r b K)
    (DeclPairs C r b K) (Corners C r b K) where
  p := Functor.pi fun i => source C r b (K.piece i)
  q := Functor.pi fun i => target C r b (K.piece i)
  r := side C r b K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  s := side C r b K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _
  p' := Functor.pi fun z => source C r b (intersection K z)
  q' := Functor.pi fun z => target C r b (intersection K z)
  r' := farSide C r b K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  s' := farSide C r b K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _
  left := corner C r b K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  right := corner C r b K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _

end SHIGURE.PolyGrid
