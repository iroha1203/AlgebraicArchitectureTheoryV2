import Formal.SHIGURE.Part4.DeformationsObstructions.BandDiagram
import Formal.SHIGURE.Part1.ContextModels
import Mathlib.CategoryTheory.Core

/-! # Declaration intersections in Proposition 12.18

## Implementation notes

Regions record the actual declaration sets, so overlapping indices
may designate the same subcontext. Dependency closure passes to
intersections without choosing a preferred presentation by indices.
The original context is recovered from both clauses of DeclarationCover.
-/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory DeclarationContext Cech
namespace Native
variable {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (c : DeclarationCover U)

/-- Cover by the retained declarations of each local context. -/
def patches (i : c.Index) : Set (Declaration P) := (c.piece i).declarations

/-- The union recovers the covered context by the two cover axioms. -/
theorem union : whole (patches c) = U.declarations := by
  ext x
  simp only [whole, Set.mem_iUnion]
  exact ⟨fun ⟨i,hi⟩ => c.subset i hi, c.covers⟩

/-- An intersection is closed under the dependencies of its declarations. -/
def context (A : Region (patches c)) : DeclarationContext P where
  declarations := A.val
  closed := by
    obtain ⟨S,_,e⟩ := A.property
    rw [e]
    intro a h x hx
    exact Set.mem_iInter₂.mpr fun i hi =>
      (c.piece i).closed (Set.mem_iInter₂.mp h i hi) hx

/-- Reading a single patch returns the original subcontext. -/
theorem context_piece (i : c.Index) : context c (piece (patches c) i) = c.piece i := rfl

/-- An intersection is also a subcontext of the original context. -/
theorem inside (A : Region (patches c)) : context c A ≤ U := by
  change A.val ⊆ U.declarations
  rw [← union c]
  exact subset_whole _ A

/-- The inclusion between two intersections is an inclusion of subcontexts. -/
theorem smaller {A B : Region (patches c)} (h : A ≤ B) : context c A ≤ context c B := h

end Native

end SHIGURE.Banded.Loop
