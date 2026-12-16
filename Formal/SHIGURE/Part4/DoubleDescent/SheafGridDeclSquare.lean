import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDeclChart
import Formal.SHIGURE.Part4.DoubleDescent.SheafGridDeclOverlap
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisExchange

/-! # The declaration comparisons on coefficient overlaps in Theorem 10.6

## Implementation notes

Compare each projection before grouping the overlap family. This uses
the naturality of the change of coefficients on the whole declaration
transition. Comparing the cells alone would omit the declaration edges.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)
open CategoryTheory.Limits

/-- Exchange declaration descent with one family of coefficient projections. -/
private def declFace (j : C.I₀ × C.I₀ → C.I₀)
    (f : ∀ z, CoverOverlap C z.1 z.2 ⟶ C.X (j z)) :=
  Functor.isoWhiskerRight
    (NatIso.pi'
      (F := Functor.pi' fun z : C.I₀ × C.I₀ =>
        Pi.eval (fun i => Whole (C.X i) U) (j z) ⋙
          (presentation (C.X (j z)) P).compare K ⋙
          ((presentation (C.X (j z)) P).valid K).ι ⋙ (baseChange K (f z)).apply)
      (G := Functor.pi' fun z : C.I₀ × C.I₀ =>
        Pi.eval (fun i => Whole (C.X i) U) (j z) ⋙
          restrictStructureFunctor (signature U) (f z) ⋙
          (presentation (CoverOverlap C z.1 z.2) P).compare K ⋙
          ((presentation (CoverOverlap C z.1 z.2) P).valid K).ι)
      (fun z => Functor.isoWhiskerLeft (Pi.eval (fun i => Whole (C.X i) U) (j z))
        (baseCompareIso K (f z)).symm))
    (groupOverlaps C K)

/-- The source and target faces insert the exchanges for the two actual projections. -/
def declSquare : Transition.Change (source C (signature U)) (target C (signature U))
    ((vertical C K).ι ⋙ (grid C K).transpose.left.apply)
    ((vertical C K).ι ⋙ (grid C K).transpose.right.apply)
    (declChart C K) (declOverlap C K) :=
  ⟨declFace C K Prod.fst fun z => pullback.fst (C.f z.1) (C.f z.2),
    declFace C K Prod.snd fun z => pullback.snd (C.f z.1) (C.f z.2)⟩

end SHIGURE.SheafGrid
