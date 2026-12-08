import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedCoefficients

/-! # Reading an original whole ordinary state from a named row cell -/

noncomputable section

namespace SHIGURE.SemanticChanges.NativeFixedReduct
open CategoryTheory Opposite

/-- Read a whole ordinary image using the named cell of its original row. -/
theorem ordinaryContextState {I : Type*} [Category I] {F G : Iᵒᵖ ⥤ Cat}
    (α : F ⟶ G) {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y)
    (cell : (F.map H.base.op).toFunctor ⋙ (α.app (op X.base)).toFunctor ≅
      (α.app (op Y.base)).toFunctor ⋙ (G.map H.base.op).toFunctor)
    (original : cell = Cat.Hom.toNatIso (eqToIso (α.naturality H.base.op))) :
    ((canonicalOrdinaryMap α).map H).fiber =
      (α.app (op X.base)).toFunctor.map H.fiber ≫ cell.hom.app Y.fiber := by
  calc
    _ = (α.app (op X.base)).toFunctor.map H.fiber ≫
        eqToHom (Functor.congr_obj (congrArg Cat.Hom.toFunctor (α.naturality H.base.op)) Y.fiber) :=
      ordinaryTotalMap_fiber α H
    _ = _ := by
      rw [original]
      exact congrArg ((α.app (op X.base)).toFunctor.map H.fiber ≫ ·)
        (Cat.eqToHom_app _ _ (α.naturality H.base.op) Y.fiber).symm

/-- The state of the composite uses the two actual row comparison components in order. -/
theorem ordinaryContextState_paste {I : Type*} [Category I] {F G K : Iᵒᵖ ⥤ Cat}
    (α : F ⟶ G) (β : G ⟶ K) {X Y : TotalCategory F.toPseudoFunctor'} (H : X ⟶ Y)
    (first : (F.map H.base.op).toFunctor ⋙ (α.app (op X.base)).toFunctor ≅
      (α.app (op Y.base)).toFunctor ⋙ (G.map H.base.op).toFunctor)
    (second : (G.map H.base.op).toFunctor ⋙ (β.app (op X.base)).toFunctor ≅
      (β.app (op Y.base)).toFunctor ⋙ (K.map H.base.op).toFunctor)
    (first_eq : first = Cat.Hom.toNatIso (eqToIso (α.naturality H.base.op)))
    (second_eq : second = Cat.Hom.toNatIso (eqToIso (β.naturality H.base.op))) :
    (((canonicalOrdinaryMap α ⋙ canonicalOrdinaryMap β).map H).fiber) =
      (β.app (op X.base)).toFunctor.map
        ((α.app (op X.base)).toFunctor.map H.fiber ≫ first.hom.app Y.fiber) ≫
          second.hom.app ((α.app (op Y.base)).toFunctor.obj Y.fiber) := by
  calc
    _ = (β.app (op X.base)).toFunctor.map (((canonicalOrdinaryMap α).map H).fiber) ≫
          second.hom.app ((α.app (op Y.base)).toFunctor.obj Y.fiber) :=
      ordinaryContextState β ((canonicalOrdinaryMap α).map H) second second_eq
    _ = _ := congrArg
      (fun state => (β.app (op X.base)).toFunctor.map state ≫
        second.hom.app ((α.app (op Y.base)).toFunctor.obj Y.fiber))
      (ordinaryContextState α H first first_eq)

/-- A functor equality identifies the dependent state maps from both paths. -/
theorem ordinaryTotal_eq_state {I : Type*} [Category I] {A D : Iᵒᵖ ⥤ Cat}
    {L M : TotalCategory A.toPseudoFunctor' ⥤ TotalCategory D.toPseudoFunctor'}
    (equal : L = M) {X Y : TotalCategory A.toPseudoFunctor'} (H : X ⟶ Y) :
    HEq ((L.map H).fiber) ((M.map H).fiber) :=
  totalFunctorEq_fiberHEq D.toPseudoFunctor' equal H

end SHIGURE.SemanticChanges.NativeFixedReduct
