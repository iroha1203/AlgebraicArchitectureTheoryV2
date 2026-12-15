import Formal.SHIGURE.Part4.HomologicalFoundations.AssemblyLower
import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleExamples

/-! # The collapse is a quasi-isomorphism with a nontrivial kernel (C.1) -/

namespace SHIGURE.Transitivity
open CategoryTheory Opposite Simplicial Grid
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)

/-- For a nonzero coefficient ring the first module of the original
short exact sequence is nonzero in every bidegree. -/
theorem lower_nonzero [Nontrivial A] (p : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) :
    ∃ x : (resolution f ⋙ Tower.lower A).obj p, x ≠ 0 := by
  obtain ⟨x, hx, he⟩ := (projection_separates f p).1
  obtain ⟨y, hy⟩ := ((resolution_short_exact f p).2.1 x).mp he
  refine ⟨y, fun h => hx ?_⟩
  exact hy.symm.trans ((congrArg ((firstMap f).app p) h).trans (map_zero _))

/-- The positive vertical degrees produce nonzero chains killed by the
quasi-isomorphism, even for the actual lower term of the transitivity sequence. -/
theorem lowerProjection_not_injective [Nontrivial A] (n : ℕ) :
    ¬ Function.Injective ((lowerProjection f).f (n+1)) := by
  let K := (alternating A).obj (resolution f ⋙ Tower.lower A)
  obtain ⟨x, hx⟩ := lower_nonzero f (op ⦋0⦌, op ⦋n+1⦌)
  let y := K.single (i := 0) (j := n+1) (Nat.zero_add (n+1)) x
  have hy : (lowerProjection f).f (n+1) y = 0 :=
    single_other K (Nat.zero_add (n+1)) x (a := n+1) (b := 0) (Or.inl (by omega))
  intro hi
  have e : y = 0 := hi (hy.trans (map_zero ((lowerProjection f).f (n+1)).hom).symm)
  exact hx ((single_same K (Nat.zero_add (n+1)) x).symm.trans
    (congrArg (fun z : K.diagonal (n+1) => z.val 0 (n+1)) e))

end SHIGURE.Transitivity
