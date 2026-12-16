import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionFixed
import Formal.SHIGURE.Part4.DoubleDescent.ReconstructionXi

/-! # Naturality on all maps and with fixed trivializations

## Implementation notes

Use one reconstruction for every local object. The identification for
each object is part of the family. Requiring an inverse functor as input
would preselect the action on arrows, which is determined instead by
full faithfulness.
-/

noncomputable section
namespace SHIGURE.Reconstruction
open CategoryTheory
universe u v w t
variable {A : Type u} [Category.{v} A] {D : Type w} [Category.{t} D] {R : A ⥤ D}
  {X Y Z : D}
variable [R.Full] [R.Faithful] (F G : ∀ X, Lift R X)

/-- Recover all arrows of the local category with their source and target choices. -/
def functor : D ⥤ A where
  obj X := (F X).obj
  map {X Y} f := (F X).descend (F Y) f
  map_id X := by
    symm
    apply Lift.unique
    rw [R.map_id, Category.id_comp, Category.comp_id]
  map_comp {X Y Z} f g := by
    symm
    apply Lift.unique
    rw [R.map_comp, Category.assoc, Lift.comm, ← Category.assoc, Lift.comm, Category.assoc]

/-- The natural comparison of the two global reconstruction functors. -/
def comparison : functor F ≅ functor G :=
  NatIso.ofComponents (fun X => (F X).xi (G X))
    (fun {X Y} f => (F X).xi_naturality (G X) (F Y) (G Y) f)

/-- At every local datum the component realizes the specified local formula. -/
theorem comparison_formula (X : D) :
    R.map ((comparison F G).hom.app X) = (F X).localIso.hom ≫ (G X).localIso.inv :=
  (F X).xi_formula (G X)

/-- The comparison is the unique one preserving the given identifications. -/
theorem comparison_unique (e : functor F ≅ functor G)
    (h : ∀ X, R.map (e.hom.app X) ≫ (G X).localIso.hom = (F X).localIso.hom) :
    e = comparison F G :=
  Iso.ext (NatTrans.ext (funext fun X => (F X).xi_unique (G X) _ (h X)))

/-- The comparison preserves a fixed identification, component by component. -/
theorem comparison_fixed {T : A} (α : X ≅ R.obj T) :
    (comparison F G).hom.app X ≫ ((G X).trivialization α).hom = ((F X).trivialization α).hom :=
  ((F X).descend_trivialization_iff (G X) α α (𝟙 _)).mpr (Category.id_comp _)

/-- Comparisons through an intermediate reconstruction satisfy the direct formula. -/
theorem comparison_trans (H : ∀ X, Lift R X) :
    comparison F G ≪≫ comparison G H = comparison F H :=
  Iso.ext (NatTrans.ext (funext fun X => congrArg Iso.hom ((F X).xi_trans (G X) (H X))))

end SHIGURE.Reconstruction
