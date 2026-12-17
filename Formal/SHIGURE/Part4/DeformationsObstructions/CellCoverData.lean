import Formal.SHIGURE.Part4.Ariadne.CellDiagramOverlap
import Formal.SHIGURE.Part4.DeformationsObstructions.CechCoverData

/-! # A single inclusion diagram retaining every kind of cell in Chapter 11

## Implementation notes

A set of vertices would lose parallel edges and would not determine which
faces and triples remain. The disjoint sum uses the original names in all
four degrees. In particular the Čech poset uses literal intersections,
so the two-set restrictions of Theorem 11.6 apply to every inclusion.
-/

noncomputable section
namespace SHIGURE.Ariadne.CellCover
open CategoryTheory Opposite Quiver Cech
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {K : Cells.{u,v,s,r} V}
  {I : Type} (U : I → Closed K)


/-- Distinguish the four kinds of cell even if some name types coincide. -/
abbrev Name (K : Cells V) := V ⊕ Edge V ⊕ K.F ⊕ K.G

/-- The set underlying a closed part, without identifying parallel edges. -/
def names (W : Closed K) : Set (Name K)
  | .inl v => v ∈ W.vertices
  | .inr (.inl e) => e ∈ W.edges
  | .inr (.inr (.inl f)) => f ∈ W.faces
  | .inr (.inr (.inr g)) => g ∈ W.triples

/-- The inclusion cover for the ordered Čech construction. -/
def sets (i : I) : Set (Name K) := names (U i)

/-- The encoding reflects inclusions in all four degrees. -/
theorem sub {W Z : Closed K} : names W ⊆ names Z ↔ W.Sub Z := by
  refine ⟨fun h => ⟨fun x => h (a := .inl x),fun x => h (a := .inr (.inl x)),
    fun x => h (a := .inr (.inr (.inl x))),fun x => h (a := .inr (.inr (.inr x)))⟩,?_⟩
  rintro h (x | e | f | g)
  · exact @h.1 x
  · exact @h.2.1 e
  · exact @h.2.2.1 f
  · exact @h.2.2.2 g

/-- The intersection in Chapter 11 is the ordinary set intersection. -/
theorem inter (W Z : Closed K) : names (W.inter Z) = names W ∩ names Z := by
  ext (x | e | f | g) <;> rfl

end SHIGURE.Ariadne.CellCover
