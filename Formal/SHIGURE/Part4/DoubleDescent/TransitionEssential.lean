import Formal.SHIGURE.Part4.DoubleDescent.TransitionChange
import Mathlib.CategoryTheory.EssentialImage

/-! # Lifting a transition through a change of restrictions in Theorem 10.6

## Implementation notes

Choose a preimage of the chart object first. Transporting the transition
along the chart identification and both comparison isomorphisms puts its
endpoints in the image of the overlap functor. Full faithfulness on overlaps
then lifts the isomorphism, so no choice of overlap objects is needed.
-/

namespace SHIGURE.Transition.Change
open CategoryTheory

universe u v w t u' v' w' t'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {C' : Type u'} [Category.{v'} C'] {D' : Type w'} [Category.{t'} D']
  {p q : C ⥤ D} {p' q' : C' ⥤ D'} {F : C ⥤ C'} {G : D ⥤ D'}

/-- The chosen chart identification lifts to an isomorphism of transitions,
giving essential surjectivity of `Change.apply` before imposing cocycle equations. -/
theorem essSurj (L : Change p q p' q' F G) [F.EssSurj] [G.Full] [G.Faithful] :
    L.apply.EssSurj where
  mem_essImage X := by
    let A := F.objPreimage X.obj
    let e : F.obj A ≅ X.obj := F.objObjPreimageIso X.obj
    let i : G.obj (p.obj A) ≅ G.obj (q.obj A) :=
      (L.src.app A).symm ≪≫ p'.mapIso e ≪≫ X.iso ≪≫ (q'.mapIso e).symm ≪≫ L.tgt.app A
    let Y : Data p q := ⟨A, G.preimageIso i⟩
    refine ⟨Y, ⟨isoMk (A := L.apply.obj Y) (B := X) e ?_⟩⟩
    simp [apply_obj, move_iso_hom, move_obj, Y, i]

end SHIGURE.Transition.Change
