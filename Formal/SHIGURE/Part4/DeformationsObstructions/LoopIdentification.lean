import Formal.SHIGURE.Part4.DeformationsObstructions.LoopInduced

/-! # Changing the local identifications in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {g : Transitions D}
  {A B : Region U} {i j k l : I}
namespace Fixed
variable {x y : D.G}

variable (e d : Identification D x)

/-- Compare two choices at each vertex via the same restricted
global object. -/
def compareVertices : Vertices D := fun i => inv (e i) ≫ d i

omit [LinearOrder I] in
/-- The comparison on a smaller region still factors through the
restriction of the same object. -/
theorem read_vertices (hi : A ≤ piece U i) :
    atVertex (compareVertices e d) hi = inv (e.read hi) ≫ d.read hi := by
  rw [atVertex_apply,compareVertices,D.cut_comp,D.cut_inv]
  rfl

/-- A change of local identifications determines a comparison in the
correction groupoid. -/
def change (g : Transitions D) : induced g e ⟶ induced g d :=
  (show Arrow _ _ from
    { app := compareVertices e d
      square := by
        intro A i j hi hj
        rw [edges_induced,edges_induced,entry_induced,entry_induced,
          read_vertices,read_vertices]
        simp only [Category.assoc,IsIso.hom_inv_id_assoc] })

/-- Different choices are isomorphic in the very same groupoid. -/
def changeIso (g : Transitions D) : induced g e ≅ induced g d := asIso (change e d g)

end Fixed

end SHIGURE.Banded.Loop
