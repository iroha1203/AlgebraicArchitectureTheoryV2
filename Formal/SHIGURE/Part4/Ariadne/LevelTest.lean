import Formal.SHIGURE.Part4.Ariadne.LevelUnique
import Formal.SHIGURE.Part4.Ariadne.LevelExample

/-! # Local computations for the two parents of three leaves -/

noncomputable section
namespace SHIGURE.Ariadne.ReferenceExample
open CellExample CategoryTheory Assembly Recode BlockStep Level
universe u
variable (k : Type u) [Field k]

/-- Test of Theorem 11.7, step 4 on the repeated three-leaf closed cover.
The map firstPair gives one parent with two children and another with one.
The scalar model supplies linear transport and finite dimensionality,
so the two local computations characterize the functor at every scope. -/
theorem paired_step (S : Set hiddenLayout.Candidate) :
    letI := scalar_finite k
    let H := frame (1 : Multiplicative k)
    let e : hiddenLayout.P.Fixed H := fun _ h => False.elim h
    let C := nodes k (scalar_linear k) hiddenLayout H e cells_isFinite tripleCover id
    let D := nodes k (scalar_linear k) hiddenLayout H e cells_isFinite tripleCover firstPair
    let P := coding k (scalar_linear k) hiddenLayout H e cells_isFinite tripleCover
      triple_covers.2 id S
    let Q := coding k (scalar_linear k) hiddenLayout H e cells_isFinite tripleCover
      triple_covers.2 firstPair S
    ∀ F : Glue C S ⥤ Glue D S, F = changeTo P Q ↔
      ∀ a, F ⋙ member D S a =
        assembleAt k (scalar_linear k) hiddenLayout H e cells_isFinite tripleCover id
          firstPair a S := by
  letI := scalar_finite k
  exact fun F => step_iff k (scalar_linear k) hiddenLayout (frame (1 : Multiplicative k))
    (fun _ h => False.elim h) cells_isFinite tripleCover triple_covers.2 id firstPair S F

end SHIGURE.Ariadne.ReferenceExample
