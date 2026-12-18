import Formal.SHIGURE.Part4.DeformationsObstructions.LoopDescent

/-! # Restriction of a global arrow in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} [Groupoid.{w} D.G]
namespace View
variable (V : View D) {x y : D.G}
open Fixed
variable [LinearOrder I] (g : Transitions D) (e : Identification D x) (d : Identification D y)

/-- Transport the restrictions to automorphisms of the fixed local
objects by the chosen identifications. -/
def vertices (f : x ⟶ y) : Vertices D :=
  fun i => inv (e i) ≫ V.read (piece U i) f ≫ d i

omit [LinearOrder I] in
/-- Reading the transported map on a common region. -/
theorem at_vertices (f : x ⟶ y) {A : Region U} {i : I} (hi : A ≤ piece U i) :
    atVertex (V.vertices e d f) hi = inv (e.read hi) ≫ V.read A f ≫ d.read hi := by
  rw [atVertex_apply,vertices,D.cut_comp,D.cut_inv,D.cut_comp,V.cut]
  rfl

/-- The transported family intertwines all the corrected transitions. -/
def comparison (f : x ⟶ y) : induced g e ⟶ induced g d :=
  (show Arrow _ _ from
    { app := V.vertices e d f
      square := by
        intro A i j hi hj
        rw [edges_induced,edges_induced,entry_induced,entry_induced,V.at_vertices,V.at_vertices]
        simp only [Category.assoc,IsIso.hom_inv_id_assoc] })

/-- The comparison has the prescribed coordinates. -/
theorem comparison_apply (f : x ⟶ y) (i : I) :
    component (V.comparison g e d f) i = inv (e i) ≫ V.read (piece U i) f ≫ d i :=
  rfl

end View

end SHIGURE.Banded.Loop
