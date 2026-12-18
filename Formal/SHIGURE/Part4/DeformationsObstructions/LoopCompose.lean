import Formal.SHIGURE.Part4.DeformationsObstructions.LoopObject

/-! # Composition of correction comparisons in Proposition 12.18 -/

noncomputable section
namespace SHIGURE.Banded.Loop
universe u v w t r z
open CategoryTheory Cech
variable {I : Type u} [LinearOrder I] {X : Type v} {U : I → Set X}
  {D : Diagram.{u,v,t,r,z} U} {g : Transitions D}
  {A B : Region U} {i j k l : I}
namespace Fixed
variable {x y z : Fixed g}

/-- Identities at all vertices give the identity comparison. -/
def identity (x : Fixed g) : Arrow x x where
  app _ := 𝟙 _
  square hi hj := by
    rw [atVertex_apply,atVertex_apply,D.cut_id,D.cut_id]
    exact (Category.comp_id (x.edges.entry hi hj)).trans (Category.id_comp _).symm

/-- Commuting squares compose on each double overlap. -/
def compose (f : Arrow x y) (b : Arrow y z) : Arrow x z where
  app i := f.app i ≫ b.app i
  square hi hj := by
    simp only [atVertex_apply,D.cut_comp]
    change _ ≫ atVertex f.app hi ≫ atVertex b.app hi =
      (atVertex f.app hj ≫ atVertex b.app hj) ≫ _
    rw [← Category.assoc,f.square,Category.assoc,b.square,Category.assoc]

/-- The inverse comparison is obtained by inverting each vertex. -/
def reverse (f : Arrow x y) : Arrow y x where
  app i := inv (f.app i)
  square hi hj := by
    simp only [atVertex_apply,D.cut_inv]
    change _ ≫ inv (atVertex f.app hi) = inv (atVertex f.app hj) ≫ _
    rw [← cancel_mono (atVertex f.app hi),Category.assoc,IsIso.inv_hom_id,
      Category.comp_id,Category.assoc,f.square,IsIso.inv_hom_id_assoc]

end Fixed

end SHIGURE.Banded.Loop
