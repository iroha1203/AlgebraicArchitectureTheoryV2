import Formal.SHIGURE.Part4.DoubleDescent.DomainRestrictionJoint
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeOrders

/-! # The double grid of tensor models in Definition 10.4

## Implementation notes

Group the coefficient charts by declaration piece. The coefficient
axis uses the first-to-second convention of Part II. Each declaration
transition goes from second to first. Its restriction on coefficient
overlaps uses the two distinct projection exchanges of (10.1).
-/

noncomputable section
namespace SHIGURE.TensorGrid
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent RealizationFamilies
  DeclarationContext.Selected TensorAxis TensorBridge WholeContext.Presentation
open DomainCover.Nerve (flat_fst flat_snd)
attribute [local instance] flat_fst flat_snd flat_member
universe u v w t a b c d
variable {S : Scheme.{u}} (C : FppfCover.{u,v} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U)

/-- The tensor models on a coefficient family, with their specified domains. -/
abbrev Charts (V : DeclarationContext P) := DomainCover.Nerve.Charts (signature V) C

/-- Tensor models on the actual double intersections in the coefficient direction. -/
abbrev Overlaps (V : DeclarationContext P) := DomainCover.Nerve.Overlaps (signature V) C

/-- The first and second projections use the flat pullback functors. -/
abbrev source (V : DeclarationContext P) := DomainCover.Nerve.source (signature V) C

/-- The target of a coefficient transition on a declaration piece. -/
abbrev target (V : DeclarationContext P) := DomainCover.Nerve.target (signature V) C

/-- Tensor models in each cell of Definition 10.4. -/
abbrev Cells := ∀ i, Charts C (K.piece i)

/-- The overlap family in the coefficient direction. -/
abbrev CoeffOverlaps := ∀ i, Overlaps C (K.piece i)

/-- Declaration intersections over the original coefficient charts. -/
abbrev DeclPairs := ∀ z, Charts C (intersection K z)

/-- Both kinds of intersections at once. -/
abbrev Corners := ∀ z, Overlaps C (intersection K z)

variable (j : K.Index × K.Index → K.Index)
  (h : ∀ z, intersection K z ≤ K.piece (j z))

/-- Restrict each chart at the selected endpoint of a declaration transition. -/
def side : Cells C K ⥤ DeclPairs C K :=
  Functor.pi' fun z => Pi.eval (fun i => Charts C (K.piece i)) (j z) ⋙
    DomainCover.Nerve.onCharts C (h z)

/-- The same declaration restriction over coefficient overlaps. -/
def farSide : CoeffOverlaps C K ⥤ Corners C K :=
  Functor.pi' fun z => Pi.eval (fun i => Overlaps C (K.piece i)) (j z) ⋙
    DomainCover.Nerve.onPairs C (h z)

/-- The exchanges of both projections at the selected endpoint of (10.1). -/
def corner : Transition.Change (Functor.pi fun i => source C (K.piece i))
    (Functor.pi fun i => target C (K.piece i))
    (Functor.pi fun z => source C (intersection K z))
    (Functor.pi fun z => target C (intersection K z))
    (side C K j h) (farSide C K j h) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Charts C (K.piece i)) (j z))
      (DomainCover.Nerve.reduct C (h z)).src,
    NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Charts C (K.piece i)) (j z))
      (DomainCover.Nerve.reduct C (h z)).tgt⟩

/-- The tensor realization of the grid in Definition 10.4. -/
def grid : Transition.Grid (Cells C K) (CoeffOverlaps C K)
    (DeclPairs C K) (Corners C K) where
  p := Functor.pi fun i => source C (K.piece i)
  q := Functor.pi fun i => target C (K.piece i)
  r := side C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  s := side C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _
  p' := Functor.pi fun z => source C (intersection K z)
  q' := Functor.pi fun z => target C (intersection K z)
  r' := farSide C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  s' := farSide C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _
  left := corner C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  right := corner C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _

end SHIGURE.TensorGrid
