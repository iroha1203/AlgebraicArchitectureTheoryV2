import Formal.SHIGURE.Part4.HomologicalFoundations.ThirdStage

/-! # Algebra and set sections at a free vertex (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Third
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Cotangent MvPolynomial
variable (k ι : Type u) [CommRing k]

/-- At a free vertex an algebra section gives a splitting on absolute
forms. The extra degeneracy on sets cannot induce that algebra map. -/
theorem free_vertex [Nontrivial k] :
    let Q := CommAlgCat.of k (MvPolynomial ι k)
    let T := single Q (AlgHom.id k Q)
    (Tower.absolute Q).map (sectionEdge T (freeSection k ι) (freeSection_spec k ι)) ≫
      (Tower.absolute Q).map (edge T) = 𝟙 ((Tower.absolute Q).obj (top T)) ∧
    ¬ ∃ s : Q →ₐ[k] stage Q 1, ∀ x : Q, s x = name Q 0 x := by
  refine ⟨?_, ?_⟩
  · rw [← Functor.map_comp, section_edge, CategoryTheory.Functor.map_id]
  · rintro ⟨s, hs⟩
    exact name_zero_ne _ _ ((hs 0).symm.trans (map_zero s))

end SHIGURE.Transitivity.Third
