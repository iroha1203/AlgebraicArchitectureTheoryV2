import Formal.SHIGURE.Part4.DoubleDescent.SheafRestrictionExchange
import Formal.SHIGURE.Part4.DoubleDescent.WholeContextSheaf
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeOrders

/-! # The double grid of relative sheaf structures of Definition 10.4

## Implementation notes

Group the open charts by declaration piece. Coefficient transitions
run from first to second, as in Part II. Declaration transitions run
from second to first. The four corners use the named restriction
comparisons on the actual geometric overlaps.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- Actual cells indexed by a context and a member of the coefficient cover. -/
abbrev Cells := ∀ i, Charts C (signature (K.piece i))

/-- Coefficient overlaps at all contexts. -/
abbrev CoeffPairs := ∀ i, Overlaps C (signature (K.piece i))

/-- Declaration intersections on all open charts. -/
abbrev DeclPairs := ∀ z, Charts C (signature (intersection K z))

/-- Both overlaps simultaneously. -/
abbrev Corners := ∀ z, Overlaps C (signature (intersection K z))

variable (j : K.Index × K.Index → K.Index)
  (h : ∀ z, intersection K z ≤ K.piece (j z))

/-- Restrict one of the two context charts on every open. -/
def side : Cells C K ⥤ DeclPairs C K :=
  Functor.pi' fun z => Pi.eval (fun i => Charts C (signature (K.piece i))) (j z) ⋙
    onCharts C (inclusion (h z))

/-- The same context restriction on every coefficient overlap. -/
def farSide : CoeffPairs C K ⥤ Corners C K :=
  Functor.pi' fun z => Pi.eval (fun i => Overlaps C (signature (K.piece i))) (j z) ⋙
    onPairs C (inclusion (h z))

/-- The two standard comparisons at the chosen declaration endpoint. -/
def corner : Transition.Change (Functor.pi (pieceSource C K)) (Functor.pi (pieceTarget C K))
    (Functor.pi fun z => source C (signature (intersection K z)))
    (Functor.pi fun z => target C (signature (intersection K z)))
    (side C K j h) (farSide C K j h) :=
  ⟨NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Charts C (signature (K.piece i))) (j z)) (reduct C (inclusion (h z))).src,
    NatIso.pi' fun z => Functor.isoWhiskerLeft
      (Pi.eval (fun i => Charts C (signature (K.piece i))) (j z)) (reduct C (inclusion (h z))).tgt⟩

/-- The grid underlying (10.1) in the sheaf realization. -/
def grid : Transition.Grid (Cells C K) (CoeffPairs C K) (DeclPairs C K) (Corners C K) where
  p := Functor.pi (pieceSource C K)
  q := Functor.pi (pieceTarget C K)
  r := side C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  s := side C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _
  p' := Functor.pi fun z => source C (signature (intersection K z))
  q' := Functor.pi fun z => target C (signature (intersection K z))
  r' := farSide C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  s' := farSide C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _
  left := corner C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _
  right := corner C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _

end SHIGURE.SheafGrid
