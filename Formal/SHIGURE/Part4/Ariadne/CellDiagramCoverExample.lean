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

open Quiver

/-- Deleting all edges prevents reading even a single loop. -/
theorem missing_edge : Along Set.univ (loop false) ∧ ¬ Along ∅ (loop false) :=
  ⟨along_all _, fun h => h.2⟩

/-- Each orientation needs the face even when every edge is retained. -/
theorem missing_face :
    let p := Step.positive (D := faces) () (loop false) (loop true)
    let q := Step.negative (D := faces) () (loop false) (loop true)
    p.inside Set.univ Set.univ ∧ q.inside Set.univ Set.univ ∧
      ¬ p.inside Set.univ ∅ ∧ ¬ q.inside Set.univ ∅ :=
  ⟨⟨trivial, along_all _, along_all _⟩, ⟨trivial, along_all _, along_all _⟩,
    fun h => h.1, fun h => h.1⟩

/-- Equal initial and final paths do not remove the face requirement. -/
theorem missing_trip :
    During Set.univ Set.univ roundTrip ∧ ¬ During Set.univ ∅ roundTrip :=
  ⟨during_all _, fun h => h.2.1⟩

/-- Keeping the whole two-dimensional part gives a strict inclusion. -/
theorem strict_sub :
    boundary.Sub (Closed.whole cells) ∧ ¬ (Closed.whole cells).Sub boundary :=
  ⟨Closed.sub_whole _, fun h => h.2.2.2 (show () ∈ (Closed.whole cells).triples from trivial)⟩

/-- Infinitely many names for the same three-cell still count separately. -/
theorem infinite_generators :
    ¬ Cells.IsFinite (V := SingleObj Bool)
      { toFaces := faces, G := ℕ, start := fun _ => vertex, finish := fun _ => vertex,
        initial := fun _ => word false, final := fun _ => word false,
        upper := fun _ => roundTrip,
        lower := fun _ => @Path.nil _ (faces.steps vertex vertex) (word false) } :=
  fun h => Infinite.not_finite (α := ℕ) h.triples

/-- A finite presentation can have an infinite cover even with one repeated piece. -/
theorem repeated :
    Closed.Covers (fun _ : ℕ => Closed.whole cells) ∧
    ¬ Closed.FiniteCover (fun _ : ℕ => Closed.whole cells) :=
  ⟨⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩,
    fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩,
    fun h => Infinite.not_finite (α := ℕ) h.1⟩

end SHIGURE.Ariadne.CellExample
