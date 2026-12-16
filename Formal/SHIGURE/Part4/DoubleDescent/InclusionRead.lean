import Formal.SHIGURE.Part4.DoubleDescent.InclusionData

/-! # The restriction functor to the category of descent data -/

noncomputable section
namespace SHIGURE.Inclusion
open CategoryTheory Opposite
universe u v w t
variable {C : Type u} [Preorder C] (F : Cᵒᵖ ⥤ Cat.{v,w}) {I : Type t} {U : I → C}
  {X : C} (h : ∀ i, U i ≤ X)

/-- Restricting a global realization gives the canonical overlap comparisons. -/
def read (A : Fiber F X) : Data F U where
  obj i := (res F (h i)).obj A
  iso i j _ hi hj := eqToIso ((successive F (h j) hj A).trans (successive F (h i) hi A).symm)
  restrict i j _ _ hi hj g := by simp [pull, eqToHom_map]
  unit i _ hi := by simp
  cocycle i j l _ hi hj hl := by simp

/-- Restrict a global map to every patch without assuming an inverse. -/
def comparison : Fiber F X ⥤ Data F U where
  obj := read F h
  map f := {
    app := fun i => (res F (h i)).map f
    comm := by
      intro i j V hi hj
      have a := Functor.congr_hom (res_comp F (h i) hi) f
      have b := Functor.congr_hom (res_comp F (h j) hj) f
      simp only [Functor.comp_map] at a b
      dsimp only [read, eqToIso]
      rw [a, b]
      simp }
  map_id _ := Data.ext fun i => (res F (h i)).map_id _
  map_comp _ _ := Data.ext fun i => (res F (h i)).map_comp _ _

end SHIGURE.Inclusion
