import Formal.SHIGURE.Part3.SemanticChanges.NativeTensorTotalObjects

/-! # Primitive carrier maps in ordinary Tensor total composition -/

universe u j h

namespace SHIGURE.SemanticChanges.TensorTheory

open CategoryTheory Opposite

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  {E : J ⥤ Presentation k} {R : CommAlgCat.{u} k}

/-- At the original representative of a theory arrow, the pulled-back state
map reads the carrier at the representative's translated sort. -/
theorem mixedPullback_map_onSort {i l : J} {f : i ⟶ l}
    (rep : Interpretation (E.obj i) (E.obj l)) (rep_eq : rep.arrow = E.map f)
    {A B : Models (E.obj l) R} (H : A ⟶ B) (s : (E.obj i).signature.SortType) :
    HEq ((((mixedModels E R).map f.op).toFunctor.map H).hom.onSort s)
      (H.hom.onSort (rep.toSubstitution.onSort s)) := by
  change HEq ((((nativeModels R).map (E.map f).op).toFunctor.map H).hom.onSort s) _
  rw [← rep_eq]
  rfl

/-- Read the original carrier composite as the first linear map followed by
the translated second map and the original theory compositor. -/
theorem mixedTotal_comp_onSort {A B C : TotalCategory (mixedSemantics E R)}
    (H : A ⟶ B) (K : B ⟶ C) (s : (E.obj A.base).signature.SortType) :
    let L := ((mixedSemantics E R).map H.base.op.toLoc).toFunctor
    let κ := ((mixedSemantics E R).mapComp K.base.op.toLoc H.base.op.toLoc).inv.toNatTrans.app
      C.fiber
    (H ≫ K).fiber.hom.onSort s =
      ((κ.hom.onSort s).comp ((L.map K.fiber).hom.onSort s)).comp (H.fiber.hom.onSort s) :=
  rfl

end SHIGURE.SemanticChanges.TensorTheory
