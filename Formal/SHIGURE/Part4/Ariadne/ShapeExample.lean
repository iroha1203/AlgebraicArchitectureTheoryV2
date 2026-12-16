import Formal.SHIGURE.Part4.Ariadne.ShapeDiagram
import Formal.SHIGURE.Part4.Ariadne.RepairExample

/-! # A nonidentity comparison in the presentation of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CategoryTheory CellExample Shape
universe u
variable {G : Type u} [CommGroup G]

/-- The two actual repaired loops give a diagram for any comparison. -/
def repairedDiagram (g : G) :
    Shape.Diagram cells (fun _ => SingleObj.star G) where
  op := (repair g).op
  cmp f := ((frame g).compare f).val
  law := (repair g).face

/-- Evaluation of the actual comparison loop in the quotient category. -/
theorem repaired_comparison (g : G) (f : cells.F) :
    (repairedDiagram g).extend.map ((project cells).map (letter cells (.forward f))) = g :=
  (repairedDiagram g).free_letter (.forward f)

/-- Keeping both original edges fails the face Law for precisely the
nonidentity comparisons, so those assignments cannot extend. -/
theorem original_diagram_iff (g : G) :
    (∃ A : Shape.Diagram cells (fun _ => SingleObj.star G),
      A.op = (selection G).base ∧ A.cmp = fun f => ((frame g).compare f).val) ↔ g = 1 := by
  constructor
  · rintro ⟨A, h, k⟩
    have e := A.law ()
    rw [h, k] at e
    exact (delta_iff g ()).mp (((frame g).delta_zero_iff ()).mpr e)
  · intro h
    exact ⟨⟨(selection G).base, fun f => ((frame g).compare f).val,
      fun f => ((frame g).delta_zero_iff f).mp ((delta_iff g f).mpr h)⟩, rfl, rfl⟩

/-- The empty word is equal to itself in the quotient, but that pair
is not a generating relation of Proposition 11.5a. Each left side
of a generator ends in a comparison letter. -/
theorem empty_not_generator :
    ¬ Shape.Rel cells (𝟙 (node cells CellExample.vertex)) (𝟙 _) := by
  intro h
  cases h

end SHIGURE.Ariadne.ReferenceExample
