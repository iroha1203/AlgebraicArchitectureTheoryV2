import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisBase
import Formal.SHIGURE.Part4.DoubleDescent.SheafAxisGlobal

/-! # Coefficient restriction of the declaration comparison in Theorem 10.6

## Implementation notes

The two routes agree on the original sheaves. Identify their transitions
by calculating the maps on every common sort, avoiding any comparison
of choices of inverse equivalences over different coefficient schemes.
-/

noncomputable section
namespace SHIGURE.SheafSupport
open AlgebraicGeometry CategoryTheory Copying DeclarationContext.Selected SheafBridge
universe u
variable {S T : Scheme.{u}} {P : PrimitivePresentation.{u}} {U : DeclarationContext P}
  (K : DeclarationCover U) (f : T ⟶ S)

/-- The exchange isomorphism on the declaration comparison, natural in all maps. -/
def baseCompareIso :
    restrictStructureFunctor (signature U) f ⋙ (presentation T P).compare K ⋙
        ((presentation T P).valid K).ι ≅
      (presentation S P).compare K ⋙ ((presentation S P).valid K).ι ⋙
        (baseChange K f).apply := by
  refine NatIso.ofComponents (fun A => Transition.isoMk (Iso.refl _) ?_) ?_
  · simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    funext ⟨i,j⟩
    apply SheafStructure.Hom.ext
    funext ⟨s,hi,hj⟩
    change edge K ((baseChange K f).move (((presentation S P).compare K).obj A).obj)
        i j s hi hj = edge K (((presentation T P).compare K).obj
          ((restrictStructureFunctor (signature U) f).obj A)).obj i j s hi hj
    rw [edge_baseChange, edge_compare, edge_compare, CategoryTheory.Functor.map_id]
    rfl
  · intro A B g
    apply Transition.hom_ext
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end SHIGURE.SheafSupport
