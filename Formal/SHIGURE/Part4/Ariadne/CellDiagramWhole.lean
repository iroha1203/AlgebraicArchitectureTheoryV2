import Formal.SHIGURE.Part4.Ariadne.CellDiagramUnion

/-! # Coverage of the entire presentation in Construction 11.2 -/

namespace SHIGURE.Ariadne
open Quiver
universe u v w t
variable {V : Type u} [Quiver.{v} V] {s t' : V}

/-- Every path uses only edges of the presentation. -/
theorem along_all (a : Path s t') : Along Set.univ a := by
  induction a with
  | nil => trivial
  | cons _ _ ih => exact ⟨ih, trivial⟩

/-- Every rewrite in the given presentation uses its actual faces and edges. -/
theorem during_all {D : Faces V} {a b : Path s t'} (c : Script D a b) :
    During Set.univ Set.univ c := by
  induction c with
  | nil => trivial
  | cons _ e ih =>
    refine ⟨ih, ?_⟩
    change Step D _ _ at e
    cases e <;> exact ⟨trivial, along_all _, along_all _⟩

namespace Closed
variable {K : Cells V}

/-- A closed part is determined by its generators in all four degrees. -/
theorem ext {U W : Closed K} (v : U.vertices = W.vertices) (e : U.edges = W.edges)
    (f : U.faces = W.faces) (g : U.triples = W.triples) : U = W := by
  cases U
  cases W
  congr

/-- All cells with their original names and all their incidences. -/
def whole (K : Cells V) : Closed K where
  vertices := Set.univ
  edges := Set.univ
  faces := Set.univ
  triples := Set.univ
  edge _ _ := ⟨trivial, trivial⟩
  face _ _ := ⟨trivial, trivial, along_all _, along_all _⟩
  triple _ _ := ⟨trivial, trivial, along_all _, along_all _, during_all _, during_all _⟩

/-- Every part lies in the original presentation. -/
theorem sub_whole (U : Closed K) : U.Sub (whole K) :=
  ⟨Set.subset_univ _, Set.subset_univ _, Set.subset_univ _, Set.subset_univ _⟩

/-- Pointwise coverage is the equality of the assembled presentation
with the original one. -/
theorem covers_iff {I : Type w} (U : I → Closed K) : Covers U ↔ union U = whole K := by
  constructor
  · intro h
    exact ext (Set.eq_univ_of_forall fun v => Set.mem_iUnion.mpr (h.vertices v))
      (Set.eq_univ_of_forall fun e => Set.mem_iUnion.mpr (h.edges e))
      (Set.eq_univ_of_forall fun f => Set.mem_iUnion.mpr (h.faces f))
      (Set.eq_univ_of_forall fun g => Set.mem_iUnion.mpr (h.triples g))
  · intro h
    refine ⟨fun v => Set.mem_iUnion.mp ?_, fun e => Set.mem_iUnion.mp ?_,
      fun f => Set.mem_iUnion.mp ?_, fun g => Set.mem_iUnion.mp ?_⟩
    · change v ∈ (union U).vertices
      rw [h]
      trivial
    · change e ∈ (union U).edges
      rw [h]
      trivial
    · change f ∈ (union U).faces
      rw [h]
      trivial
    · change g ∈ (union U).triples
      rw [h]
      trivial

end Closed
end SHIGURE.Ariadne
