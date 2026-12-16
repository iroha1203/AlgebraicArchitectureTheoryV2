import Formal.SHIGURE.Part4.Ariadne.CellDiagramExample
import Formal.SHIGURE.Part4.Ariadne.CellDiagramWhole

/-! # Omitting a three-cell in a closed cover of Construction 11.2 -/

namespace SHIGURE.Ariadne.CellExample

/-- Retain everything up to degree two. -/
def boundary : Closed cells where
  vertices := Set.univ
  edges := Set.univ
  faces := Set.univ
  triples := ∅
  edge := (Closed.whole cells).edge
  face := (Closed.whole cells).face
  triple _ h := False.elim h

/-- Even after covering all faces, a family of copies of the boundary
misses the named comparison of two rewrite sequences. -/
theorem misses (I : Type*) : ¬ Closed.Covers (fun _ : I => boundary) := by
  intro h
  obtain ⟨_, h⟩ := h.triples ()
  exact h

/-- A closed region cannot retain the comparison without the face.
The two occurrences have opposite signs but both require the face. -/
theorem needs_face (U : Closed cells) (h : () ∈ U.triples) : () ∈ U.faces := by
  have a := (U.triple () h).2.2.2.2.1
  exact a.2.1

/-- Adding the whole cell makes a finite closed cover. -/
theorem covers :
    Closed.FiniteCover (fun i : Bool => if i then boundary else Closed.whole cells) :=
  ⟨inferInstance, fun _ => ⟨false, trivial⟩, fun _ => ⟨false, trivial⟩,
    fun _ => ⟨false, trivial⟩, fun _ => ⟨false, trivial⟩⟩

end SHIGURE.Ariadne.CellExample
