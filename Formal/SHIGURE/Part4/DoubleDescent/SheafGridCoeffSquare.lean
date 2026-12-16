import Formal.SHIGURE.Part4.DoubleDescent.SheafGridTests

/-! # Coefficient descent on the two declaration endpoints in Theorem 10.6

## Implementation notes

The declaration intersections carry different signatures. Assemble the
two comparisons of (10.1) separately, evaluating at the selected endpoint
before changing signature. Comparing just the underlying chart objects
would lose the square on the geometric overlaps.
-/

noncomputable section
namespace SHIGURE.SheafGrid
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafCover
  SheafCover.Nerve SheafSupport SheafBridge WholeContext.Presentation
universe u v w t a b c d
variable {S : Scheme.{u}} (C : Scheme.OpenCover.{u} S)
  {P : PrimitivePresentation.{u}} {U : DeclarationContext P} (K : DeclarationCover U)

/-- The coefficient comparison of Theorem 10.3 for each declaration piece. -/
def coeffChart : (presentation S P).Charts K ⥤ (horizontal C K).FullSubcategory :=
  Transition.Family.chart (pieceSource C K) (pieceTarget C K)
    (fun i => SheafCover.Nerve.valid C (signature (K.piece i)))
    (fun i => SheafCover.Nerve.compare C (signature (K.piece i)))

/-- Compare the two orders on the endpoint selected by each declaration intersection. -/
private def coeffFace (j : K.Index × K.Index → K.Index)
    (h : ∀ z, intersection K z ≤ K.piece (j z)) :
    coeffChart C K ⋙ (horizontal C K).ι ⋙ (corner C K j h).apply ≅
      (Functor.pi' fun z => Pi.eval (fun i => Whole S (K.piece i)) (j z) ⋙
        restrictDeclarationsFunctor S (inclusion (h z))) ⋙
        overlapComparison C (fun z => signature (intersection K z)) :=
  Functor.isoWhiskerRight
    (NatIso.pi'
      (F := Functor.pi' fun z : K.Index × K.Index =>
        Pi.eval (fun i => Whole S (K.piece i)) (j z) ⋙
          SheafCover.Nerve.compare C (signature (K.piece (j z))) ⋙
          (SheafCover.Nerve.valid C (signature (K.piece (j z)))).ι ⋙
          (reduct C (inclusion (h z))).apply)
      (G := Functor.pi' fun z : K.Index × K.Index =>
        Pi.eval (fun i => Whole S (K.piece i)) (j z) ⋙
          restrictDeclarationsFunctor S (inclusion (h z)) ⋙
          SheafCover.Nerve.compare C (signature (intersection K z)) ⋙
          (SheafCover.Nerve.valid C (signature (intersection K z))).ι)
      (fun z => Functor.isoWhiskerLeft (Pi.eval (fun i => Whole S (K.piece i)) (j z))
        (compareReductIso C (inclusion (h z))).symm))
    (Transition.Family.bundle
      (fun z => SheafCover.Nerve.source C (signature (intersection K z)))
      (fun z => SheafCover.Nerve.target C (signature (intersection K z))))

/-- Send declaration transitions to identifications of coefficient transitions
using both endpoint comparisons of Definition 10.4. -/
def coeffSquare : Transition.Change ((presentation S P).source K) ((presentation S P).target K)
    ((horizontal C K).ι ⋙ (grid C K).left.apply)
    ((horizontal C K).ι ⋙ (grid C K).right.apply)
    (coeffChart C K) (overlapComparison C (fun z => signature (intersection K z))) :=
  ⟨coeffFace C K Prod.snd fun _ => (Inclusion.Native.meets P).right _ _,
    coeffFace C K Prod.fst fun _ => (Inclusion.Native.meets P).left _ _⟩

end SHIGURE.SheafGrid
