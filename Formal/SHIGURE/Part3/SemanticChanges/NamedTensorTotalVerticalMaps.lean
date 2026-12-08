import Formal.SHIGURE.Part3.SemanticChanges.TotalModificationTransport

/-! # Total transport of original vertical arrows -/

universe u v j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct

open CategoryTheory CategoryTheory.Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- Totalizing an actual theory transformation acts on vertical arrows by its
original row action. Its action on the total identity cancels the unit. -/
theorem totalMap_vertical {J : Type j} [Category.{h} J] {F G : TheorySemantics.{j,h,u,v} J}
    (α : F ⟶ G) (i : J) {A B : F.obj ⟨op i⟩} (h : A ⟶ B) :
    (Pseudofunctor.CoGrothendieck.map α).map ((Pseudofunctor.CoGrothendieck.ι F i).map h) =
      (Pseudofunctor.CoGrothendieck.ι G i).map ((α.app ⟨op i⟩).toFunctor.map h) := by
  let M := (α.app ⟨op i⟩).toFunctor
  let u := (F.mapId ⟨op i⟩).inv.toNatTrans.app B
  let v := (G.mapId ⟨op i⟩).inv.toNatTrans.app (M.obj B)
  let χ := (α.naturality (𝟙 i).op.toLoc).hom.toNatTrans.app B
  have cancel : M.map u ≫ χ = v := by
    have identity := Pseudofunctor.CoGrothendieck.Hom.congr
      ((Pseudofunctor.CoGrothendieck.map α).map_id ((Pseudofunctor.CoGrothendieck.ι F i).obj B))
    simpa only [eqToHom_refl, Category.comp_id] using identity
  refine Pseudofunctor.CoGrothendieck.Hom.ext
    ((Pseudofunctor.CoGrothendieck.map α).map ((Pseudofunctor.CoGrothendieck.ι F i).map h))
    ((Pseudofunctor.CoGrothendieck.ι G i).map (M.map h)) rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  change M.map (h ≫ u) ≫ χ = M.map h ≫ v
  rw [Functor.map_comp, Category.assoc, cancel]

end SHIGURE.SemanticChanges.NativeFixedReduct
