import Formal.SHIGURE.Part4.DeformationsObstructions.ConormalIso
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # The sequence of additive sheaves in (12.6) -/

noncomputable section
namespace SHIGURE.Conormal
open CategoryTheory CategoryTheory.Limits
universe u v w t
open Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {N E Q : Sheaf J Ab.{max u v}} (i : N ⟶ E) (p : E ⟶ Q)
namespace Sequence
variable (inj : ∀ X, Function.Injective (i.val.app X))
  (im : ∀ X (x : E.val.obj X), p.val.app X x = 0 ↔ ∃ y, i.val.app X y = x)

include inj in
/-- Sectionwise injectivity gives a monomorphism of sheaves. -/
theorem mono : Mono i where
  right_cancellation a b e := by
    apply Sheaf.hom_ext
    ext X x
    exact inj X (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((sheafToPresheaf J Ab).congr_map e) X) x)

include im in
/-- The composite vanishes as a morphism of additive sheaves. -/
theorem zero : i ≫ p = 0 := by
  apply Sheaf.hom_ext
  ext X x
  exact (im X _).mpr ⟨x,rfl⟩

include inj im in
/-- Factor an arbitrary map killed by the projection, using unique preimages
to recover additivity and naturality. -/
theorem factor {T : Sheaf J Ab.{max u v}} (a : T ⟶ E) (ha : a ≫ p = 0) :
    ∃ b : T ⟶ N, b ≫ i = a := by
  choose b hb using fun X (x : T.val.obj X) => (im X (a.val.app X x)).mp
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((sheafToPresheaf J Ab).congr_map ha) X) x)
  let g (X : Cᵒᵖ) : T.val.obj X →+ N.val.obj X := AddMonoidHom.mk' (b X) (by
    intro x y
    apply inj X
    rw [map_add,hb,hb,hb,map_add])
  have nat : ∀ X Y (f : X ⟶ Y),
      T.val.map f ≫ AddCommGrpCat.ofHom (g Y) = AddCommGrpCat.ofHom (g X) ≫ N.val.map f := by
    intro X Y f
    ext x
    apply inj Y
    change i.val.app Y (b Y (T.val.map f x)) = i.val.app Y (N.val.map f (b X x))
    rw [hb,NatTrans.naturality_apply,NatTrans.naturality_apply,hb]
  exact ⟨⟨⟨fun X => AddCommGrpCat.ofHom (g X),nat⟩⟩,
    Sheaf.hom_ext _ _ (NatTrans.ext (funext fun X =>
      AddCommGrpCat.hom_ext (AddMonoidHom.ext (hb X))))⟩

end Sequence

end SHIGURE.Conormal
