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

/-- A representative of the given theory arrow computes the mixed pullback used in the carrier
formula of Theorem 7.7. -/
private theorem mixedPullback_representative {i l : J} {f : i ⟶ l}
    (rep : Interpretation (E.obj i) (E.obj l)) (rep_eq : rep.arrow = E.map f) :
    ((mixedModels E R).map f.op).toFunctor = modelPullback rep R := by
  change ((nativeModels R).map (E.map f).op).toFunctor = _
  rw [← rep_eq]
  rfl

/-- The first original state map, with its target identified by the actual theory representative. -/
noncomputable def mixedStateAtRepresentative {A B : TotalCategory (mixedSemantics E R)} (H : A ⟶ B)
    (rep : Interpretation (E.obj A.base) (E.obj B.base)) (rep_eq : rep.arrow = E.map H.base) :
    A.fiber ⟶ (modelPullback rep R).obj B.fiber :=
  H.fiber ≫ eqToHom (Functor.congr_obj (mixedPullback_representative rep rep_eq) B.fiber)

/-- Transport along a target model equality leaves the first linear map unchanged up to retyping in
Theorem 7.7. -/
private theorem onSort_comp_eqToHom {P : Presentation k} {A B B' : Models P R}
    (H : A ⟶ B) (e : B = B') (s : P.signature.SortType) :
    HEq ((H ≫ eqToHom e).hom.onSort s) (H.hom.onSort s) := by
  subst B'
  simp

/-- Identifying the target of the first state map leaves its original carrier map. -/
theorem mixedStateAtRepresentative_onSort {A B : TotalCategory (mixedSemantics E R)} (H : A ⟶ B)
    (rep : Interpretation (E.obj A.base) (E.obj B.base)) (rep_eq : rep.arrow = E.map H.base)
    (s : (E.obj A.base).signature.SortType) :
    HEq ((mixedStateAtRepresentative H rep rep_eq).hom.onSort s) (H.fiber.hom.onSort s) :=
  onSort_comp_eqToHom H.fiber (Functor.congr_obj (mixedPullback_representative rep rep_eq) B.fiber) s

/-- Equal pullback functors let the composite in Theorem 7.7 use the representative to read the
second carrier map. -/
private theorem model_comp_change_pullback {P Q : Presentation k} {L L' : Models Q R ⥤ Models P R}
    (e : L = L') {A : Models P R} {B C : Models Q R} (H : A ⟶ L.obj B) (K : B ⟶ C)
    (s : P.signature.SortType) :
    HEq ((H ≫ L.map K).hom.onSort s)
      (((H ≫ eqToHom (Functor.congr_obj e B)) ≫ L'.map K).hom.onSort s) := by
  subst L'
  simp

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

/-- On the original carriers the theory compositor is retyping, and the second
linear map is read at the sort translated by the first theory arrow. -/
theorem mixedTotal_comp_onSort_translated {A B C : TotalCategory (mixedSemantics E R)}
    (H : A ⟶ B) (K : B ⟶ C)
    (rep : Interpretation (E.obj A.base) (E.obj B.base)) (rep_eq : rep.arrow = E.map H.base)
    (s : (E.obj A.base).signature.SortType) :
    HEq ((H ≫ K).fiber.hom.onSort s)
      ((K.fiber.hom.onSort (rep.toSubstitution.onSort s)).comp
        ((mixedStateAtRepresentative H rep rep_eq).hom.onSort s)) := by
  let F := mixedModels E R
  let L := (F.map H.base.op).toFunctor
  let e := Functor.congr_obj (congrArg Cat.Hom.toFunctor (F.map_comp K.base.op H.base.op).symm) C.fiber
  have state : (H ≫ K).fiber = (H.fiber ≫ L.map K.fiber) ≫ eqToHom e := by
    rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, Category.assoc]
    simp only [mixedSemantics, Functor.toPseudoFunctor'_mapComp, eqToIso.inv, Cat.eqToHom_app]
    rfl
  rw [state]
  refine (onSort_comp_eqToHom (H.fiber ≫ L.map K.fiber) e s).trans ?_
  let repIso : L = modelPullback rep R := mixedPullback_representative rep rep_eq
  refine (model_comp_change_pullback repIso H.fiber K.fiber s).trans ?_
  have translated : ((modelPullback rep R).map K.fiber).hom.onSort s =
      K.fiber.hom.onSort (rep.toSubstitution.onSort s) := by
    apply eq_of_heq
    exact (congr_arg_heq (fun L : Models (E.obj B.base) R ⥤ Models (E.obj A.base) R =>
      (L.map K.fiber).hom.onSort s) repIso).symm.trans
        (mixedPullback_map_onSort rep rep_eq K.fiber s)
  apply heq_of_eq
  change (((modelPullback rep R).map K.fiber).hom.onSort s).comp
      ((mixedStateAtRepresentative H rep rep_eq).hom.onSort s) = _
  rw [translated]

end SHIGURE.SemanticChanges.TensorTheory
