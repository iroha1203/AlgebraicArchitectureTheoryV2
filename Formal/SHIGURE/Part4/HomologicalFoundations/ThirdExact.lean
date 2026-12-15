import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdFunctor
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdInsert
import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdContract

/-! # The augmented complex of absolute forms at a split stage (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Third
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open AlgebraicTopology AlternatingFaceMapComplex
variable (T : Tower A) (s : T.Q →ₐ[k] stage T.Q 1)
  (hs : (evaluate T.Q 0).comp s = AlgHom.id k T.Q)

/-- The augmentation coequalizes the two faces on towers. -/
theorem parallel (i j : Fin 2) :
    actLayer T (SimplexCategory.δ i).toOrderHom ≫ edge T =
      actLayer T (SimplexCategory.δ j).toOrderHom ≫ edge T := by
  apply Tower.Hom.ext <;> exact (pull_empty T.Q (SimplexCategory.δ i).toOrderHom).trans
    (pull_empty T.Q (SimplexCategory.δ j).toOrderHom).symm

variable (F : Tower A ⥤ ModuleCat.{u} A)
include hs

/-- Any module-valued functor preserves the split surjection. -/
theorem onto : Function.Surjective (F.map (edge T)).hom := by
  intro x
  refine ⟨(F.map (sectionEdge T s hs)).hom x, ?_⟩
  have h := congrArg F.map (section_edge T s hs)
  rw [Functor.map_comp, F.map_id] at h
  exact ConcreteCategory.congr_hom h x

/-- The two faces of the extra degeneracy contract the augmentation kernel. -/
theorem zero_exact :
    Function.Exact (objD (tower T ⋙ F) 0).hom (F.map (edge T)).hom := by
  refine vertex_exact (tower T ⋙ F) (F.map (edge T)) (F.map (insert T s hs 0))
    (F.map (sectionEdge T s hs)) ?_ ?_ ?_
  · have h := congrArg F.map (parallel T 0 1)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  · have h := congrArg F.map (insert_first T s hs)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  · have h := congrArg F.map (insert_last T s hs 0)
    rw [Functor.map_comp, F.map_id] at h
    exact h

/-- The higher face identities give exactness in every positive degree. -/
theorem succ_exact (n : ℕ) :
    Function.Exact (objD (tower T ⋙ F) (n+1)).hom (objD (tower T ⋙ F) n).hom := by
  refine last_exact (tower T ⋙ F) n (F.map (insert T s hs (n+1)))
    (F.map (insert T s hs n)) ?_ ?_
  · intro i
    have h := congrArg F.map (insert_face T s hs n i)
    rw [Functor.map_comp, Functor.map_comp] at h
    exact h
  · have h := congrArg F.map (insert_last T s hs (n+1))
    rw [Functor.map_comp, F.map_id] at h
    exact h

end SHIGURE.Transitivity.Third
