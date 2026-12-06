import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheoryFamily
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

/-! # Native modification components on the actual total category

The existing CoGrothendieck map transports strong transformations. A
modification supplies a natural transformation between those actual functors.
Its total component uses the existing fiber inclusion, retaining the original
native component and the required theory-unit comparison explicitly.
-/

universe u v w z

noncomputable section

namespace SHIGURE.SemanticChanges.TotalModificationTransport

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {J : Type u} [Category.{v} J] {F G : TheorySemantics.{u,v,w,z} J}
  {α β : F ⟶ G}

/-- The original native transformation at one original theory index. -/
def nativeComponent (m : α ⟶ β) (T : J) :
    (α.app ⟨Opposite.op T⟩).toFunctor ⟶ (β.app ⟨Opposite.op T⟩).toFunctor :=
  (m.as.app ⟨Opposite.op T⟩).toNatTrans

/-- Modification naturality and native-map naturality give the complete original state square. -/
theorem stateSquare (m : α ⟶ β) {X Y : TotalCategory F} (h : X ⟶ Y) :
    (α.app ⟨Opposite.op X.base⟩).toFunctor.map h.fiber ≫
        (α.naturality h.base.op.toLoc).hom.toNatTrans.app Y.fiber ≫
        (G.map h.base.op.toLoc).toFunctor.map ((nativeComponent m Y.base).app Y.fiber) =
      (nativeComponent m X.base).app X.fiber ≫
        (β.app ⟨Opposite.op X.base⟩).toFunctor.map h.fiber ≫
        (β.naturality h.base.op.toLoc).hom.toNatTrans.app Y.fiber := by
  have square := congrArg (fun t => t.toNatTrans.app Y.fiber)
    (m.as.naturality h.base.op.toLoc)
  change (nativeComponent m X.base).app
        ((F.map h.base.op.toLoc).toFunctor.obj Y.fiber) ≫
      (β.naturality h.base.op.toLoc).hom.toNatTrans.app Y.fiber =
    (α.naturality h.base.op.toLoc).hom.toNatTrans.app Y.fiber ≫
      (G.map h.base.op.toLoc).toFunctor.map ((nativeComponent m Y.base).app Y.fiber) at square
  rw [← square, ← Category.assoc,
    (nativeComponent m X.base).naturality h.fiber, Category.assoc]

/-- A native modification acts on the actual total functors through the existing fiber inclusion. -/
def mapModification (m : α ⟶ β) :
    Pseudofunctor.CoGrothendieck.map α ⟶ Pseudofunctor.CoGrothendieck.map β where
  app X := (Pseudofunctor.CoGrothendieck.ι G X.base).map
    ((nativeComponent m X.base).app X.fiber)
  naturality {X Y} h := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp)
    have square := stateSquare m h
    simp [Pseudofunctor.CoGrothendieck.map, Pseudofunctor.CoGrothendieck.ι,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
      G.mapComp_id_left_inv_app, G.mapComp_id_right_inv_app,
      Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom, Category.assoc, ← Cat.Hom₂.comp_app,
      ← (G.mapId ⟨Opposite.op X.base⟩).inv.toNatTrans.naturality_assoc]
    simp only [← Category.assoc]
    congr 1
    simpa only [Category.assoc] using square

/-- The whole original native isomorphism at a theory index. -/
def nativeIso (e : α ≅ β) (T : J) :
    (α.app ⟨Opposite.op T⟩).toFunctor ≅ (β.app ⟨Opposite.op T⟩).toFunctor :=
  Cat.Hom.toNatIso (CoefficientTheoryFamily.modificationAt e T)

/-- An invertible native modification gives the actual total functor comparison. -/
def mapModificationIso (e : α ≅ β) :
    Pseudofunctor.CoGrothendieck.map α ≅ Pseudofunctor.CoGrothendieck.map β :=
  NatIso.ofComponents
    (fun X => (Pseudofunctor.CoGrothendieck.ι G X.base).mapIso
      ((nativeIso e X.base).app X.fiber))
    (fun h => (mapModification e.hom).naturality h)

/-- The total comparison keeps the original theory index by its identity map. -/
@[simp] theorem mapModificationIso_base (e : α ≅ β) (X : TotalCategory F) :
    ((mapModificationIso e).hom.app X).base = 𝟙 X.base := rfl

/-- The state component is the original native component followed by the actual theory unit. -/
@[simp] theorem mapModificationIso_state (e : α ≅ β) (X : TotalCategory F) :
    ((mapModificationIso e).hom.app X).fiber =
      (nativeIso e X.base).hom.app X.fiber ≫
        (G.mapId ⟨Opposite.op X.base⟩).inv.toNatTrans.app
          ((β.app ⟨Opposite.op X.base⟩).toFunctor.obj X.fiber) := rfl

/-- Removing the explicit theory-unit transport recovers the entire original native component. -/
theorem mapModificationIso_native_recovered (e : α ≅ β) (X : TotalCategory F) :
    ((mapModificationIso e).hom.app X).fiber ≫
        (G.mapId ⟨Opposite.op X.base⟩).hom.toNatTrans.app
          ((β.app ⟨Opposite.op X.base⟩).toFunctor.obj X.fiber) =
      (nativeIso e X.base).hom.app X.fiber := by
  rw [mapModificationIso_state]
  simp only [Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app]
  exact @Category.comp_id (G.obj ⟨Opposite.op X.base⟩)
    (inferInstance : Category (G.obj ⟨Opposite.op X.base⟩)) _ _
    ((nativeIso e X.base).hom.app X.fiber)

end SHIGURE.SemanticChanges.TotalModificationTransport
