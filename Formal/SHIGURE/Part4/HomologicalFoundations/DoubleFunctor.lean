import Formal.SHIGURE.Part4.HomologicalFoundations.DoubleMap

/-! # The bisimplicial polynomial tower for transitivity (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity
open PolynomialResolution CategoryTheory Opposite
universe u
variable {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (f : B →ₐ[k] A)
  {i i' i'' j j' j'' : ℕ} (u : Fin i' →o Fin i) (v : Fin j' →o Fin j)
  (u' : Fin i'' →o Fin i') (v' : Fin j'' →o Fin j')

/-- The identity acts trivially in the horizontal direction. -/
theorem horizontal_id (i j : ℕ) :
    horizontal f (OrderHom.id : Fin i →o Fin i) j = RingHom.id _ := by
  unfold horizontal
  rw [pull_id]
  exact vary_id _ _

/-- Composition in the first variable follows from the composition of
the maps on both rings used in the second resolution. -/
theorem horizontal_comp (j : ℕ) :
    (horizontal f u' j).comp (horizontal f u j) = horizontal f (u.comp u') j := by
  unfold horizontal
  rw [vary_comp, ← pull_comp B u' u]
  rfl

/-- Identity law including the augmented edges. -/
theorem pairMap_id (i j : ℕ) :
    pairMap f (OrderHom.id : Fin i →o Fin i) (OrderHom.id : Fin j →o Fin j) =
      𝟙 (pair f i j) := by
  apply Tower.Hom.ext
  · exact pull_id B i
  · apply AlgHom.ext
    intro x
    change pull (target f i) OrderHom.id (horizontal f OrderHom.id j x) = x
    rw [horizontal_id, pull_id]
    rfl

/-- Composition law on all pairs of ordinals, including zero. -/
theorem pairMap_comp :
    pairMap f u v ≫ pairMap f u' v' = pairMap f (u.comp u') (v.comp v') := by
  apply Tower.Hom.ext
  · exact pull_comp B u' u
  · apply AlgHom.ext
    intro x
    change pull (target f i'') v' (horizontal f u' j'
      (pull (target f i') v (horizontal f u j x))) =
        pull (target f i'') (v.comp v') (horizontal f (u.comp u') j x)
    rw [horizontal_pull, ← RingHom.comp_apply, horizontal_comp, ← AlgHom.comp_apply, pull_comp]

/-- The unaugmented bisimplicial tower associated to the ring maps k → B → A. -/
def resolution : SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ ⥤ Tower A where
  obj p := pair f (p.1.unop.len + 1) (p.2.unop.len + 1)
  map α := pairMap f α.1.unop.toOrderHom α.2.unop.toOrderHom
  map_id _ := pairMap_id f _ _
  map_comp α β := (pairMap_comp f α.1.unop.toOrderHom α.2.unop.toOrderHom
    β.1.unop.toOrderHom β.2.unop.toOrderHom).symm

end SHIGURE.Transitivity
