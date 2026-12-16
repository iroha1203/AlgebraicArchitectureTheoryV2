import Formal.SHIGURE.Part4.Ariadne.FaithImage

/-! # Equation (8.2) on the image of the fixed presentation

The quotient retains exactly the ambient images of fixed arrows.
Descent and recovery use the same ambient diagram isomorphism.
-/

noncomputable section
namespace SHIGURE.Ariadne.FixedShape
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits ConstrainedChanges
universe i j k l m n
variable {I : Type i} [Category.{j} I] {J : Type k} [Category.{l} J]
  {E : Type m} [Category.{n} E] (F : I ⥤ J) (d : I ⥤ E)

variable (h : Compatible F d)

/-- Retain the entire ambient diagram and descend the fixed identification. -/
def atImage (A : DiagramCompletion F d) : DiagramCompletion (image F) (reference F d h) :=
  diagramCompletionObj _ _ A.fst.of (imageIdentification F d h A)

/-- Descent of the fixed arrows preserves and reflects equation (8.2). -/
theorem image_iff {A B : DiagramCompletion F d} (g : A.fst.of ≅ B.fst.of) :
    isoWhiskerLeft F g ≪≫ fixedIdentification F d B = fixedIdentification F d A ↔
      isoWhiskerLeft (image F) g ≪≫ fixedIdentification _ _ (atImage F d h B) =
        fixedIdentification _ _ (atImage F d h A) := by
  constructor
  · intro eqn
    apply Iso.ext
    apply NatTrans.ext
    funext x
    exact NatTrans.congr_app (congrArg Iso.hom eqn) x.as
  · intro eqn
    apply Iso.ext
    apply NatTrans.ext
    funext x
    exact NatTrans.congr_app (congrArg Iso.hom eqn) ((CategoryTheory.Quotient.functor F.homRel).obj x)

/-- Descend the identification, preserving the whole ambient isomorphism. -/
def imageFunctor : DiagramCompletion F d ⥤ DiagramCompletion (image F) (reference F d h) where
  obj := atImage F d h
  map {A B} f := endpointFiberHom _ _ f.fst (Core.hom_ext
    (congrArg Iso.hom ((image_iff F d h (A := A) (B := B) f.fst.iso).mp
      (diagramCompletion_comparison F d f))))
  map_id _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  map_comp _ _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

/-- Recover every comparison between the images of two records. -/
def imageHomEquiv (A B : DiagramCompletion F d) :
    (A ⟶ B) ≃ (atImage F d h A ⟶ atImage F d h B) where
  toFun := (imageFunctor F d h).map
  invFun f := endpointFiberHom _ _ f.fst (Core.hom_ext
    (congrArg Iso.hom ((image_iff F d h (A := A) (B := B) f.fst.iso).mpr
      (diagramCompletion_comparison _ _ f))))
  left_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)
  right_inv _ := CategoricalPullback.hom_ext rfl (Subsingleton.elim _ _)

end SHIGURE.Ariadne.FixedShape
