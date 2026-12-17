import Formal.SHIGURE.Part4.DeformationsObstructions.SagaReadingData

/-! # Unique natural comparison on repair words of Theorem 12.6 -/

noncomputable section
namespace SHIGURE.Saga
open CategoryTheory Opposite
universe u v w t r s
variable {C : Type u} [Category.{v} C]

namespace Reading
variable {P : Presentation.{u,v,w} C} {E : Equations.{u,v,w,t,r,s} C}
variable (L : Reading P E)

/-- Free additive extension before killing any repair relations. -/
def extend (A : Cᵒᵖ) : P.Word A →+ E.Ring A := FreeAbelianGroup.lift (L.chi A)

/-- Evaluation on the generating atom. -/
theorem extend_of (A : Cᵒᵖ) (a : P.S.obj A) :
    L.extend A (FreeAbelianGroup.of a) = L.chi A a := FreeAbelianGroup.lift_apply_of _ _

/-- There is no freedom in the additive comparison once the readings are fixed. -/
theorem unique (A : Cᵒᵖ) (g : P.Word A →+ E.Ring A)
    (h : ∀ a, g (FreeAbelianGroup.of a) = L.chi A a) : g = L.extend A :=
  FreeAbelianGroup.lift_ext _ _ fun a => (h a).trans (L.extend_of A a).symm

/-- Both composites agree by calculation on atoms. -/
theorem extend_map {A B : Cᵒᵖ} (f : A ⟶ B) :
    (L.extend B).comp (P.words.map f).hom =
      (E.cut f).toAddMonoidHom.comp (L.extend A) := by
  apply FreeAbelianGroup.lift_ext
  intro a
  change L.extend B (FreeAbelianGroup.map (P.S.map f) (FreeAbelianGroup.of a)) =
    E.cut f (L.extend A (FreeAbelianGroup.of a))
  rw [FreeAbelianGroup.map_of_apply,extend_of,extend_of,chi_map]

/-- The comparison on the full intersection diagram. -/
def comparison : P.words ⟶ E.coeff where
  app A := AddCommGrpCat.ofHom (L.extend A)
  naturality _ _ f := AddCommGrpCat.hom_ext (L.extend_map f)

end Reading

end SHIGURE.Saga
