import Formal.SHIGURE.Part3.SemanticChanges.ChangeNerveEvaluatedCoherence

/-! # Pasting comparisons reflected by fully faithful path evaluation

The three lemmas preserve the given comparisons between the original routes.
They compose the evaluations using the same `paste` as the path action.
-/

noncomputable section

namespace SHIGURE.SemanticChanges.EvaluatedTransport

open CategoryTheory

variable {X Y A B : Type*} [Category* X] [Category* Y] [Category* A] [Category* B]
  {E₀ : X ⥤ A} {E₁ : Y ⥤ B} {L R : X ⥤ Y} {M N : A ⥤ B}
  (faithful : E₁.FullyFaithful)
  (left : L ⋙ E₁ ≅ E₀ ⋙ M) (right : R ⋙ E₁ ≅ E₀ ⋙ N)
  (semantic : M ≅ N)

/-- Read the lifted comparison on a path after composing the original evaluation comparisons. -/
private theorem lift_app_paste (x : X) :
    E₁.map ((lift faithful left right semantic).hom.app x) ≫ right.hom.app x =
      left.hom.app x ≫ semantic.hom.app (E₀.obj x) :=
  congrArg (fun e => e.hom.app x) (lift_paste faithful left right semantic)

/-- Pasting two lifted comparisons keeps the same vertical semantic composite. -/
theorem lift_trans {R' : X ⥤ Y} {N' : A ⥤ B}
    (last : R' ⋙ E₁ ≅ E₀ ⋙ N') (next : N ≅ N') :
    lift faithful left right semantic ≪≫ lift faithful right last next =
      lift faithful left last (semantic ≪≫ next) := by
  apply lift_unique
  apply Iso.ext
  apply NatTrans.ext
  funext x
  change E₁.map
      ((lift faithful left right semantic).hom.app x ≫ (lift faithful right last next).hom.app x) ≫
        last.hom.app x =
      left.hom.app x ≫ (semantic.hom.app (E₀.obj x) ≫ next.hom.app (E₀.obj x))
  rw [Functor.map_comp, Category.assoc, lift_app_paste faithful right last next x,
    ← Category.assoc, lift_app_paste faithful left right semantic x, Category.assoc]

/-- Postcomposition of a lifted comparison agrees with the lift of the
postcomposed semantic comparison, using the original second evaluation square. -/
theorem lift_whiskerRight
    {Z C : Type*} [Category* Z] [Category* C] {E₂ : Z ⥤ C}
    (target : E₂.FullyFaithful) {H : Y ⥤ Z} {Q : B ⥤ C}
    (outer : H ⋙ E₂ ≅ E₁ ⋙ Q) :
    Functor.isoWhiskerRight (lift faithful left right semantic) H =
      lift target (paste left outer) (paste right outer) (Functor.isoWhiskerRight semantic Q) := by
  apply lift_unique
  apply Iso.ext
  apply NatTrans.ext
  funext x
  let f := (lift faithful left right semantic).hom.app x
  have hx := lift_app_paste faithful left right semantic x
  have hn := outer.hom.naturality f
  change E₂.map (H.map f) ≫ outer.hom.app (R.obj x) =
    outer.hom.app (L.obj x) ≫ Q.map (E₁.map f) at hn
  simp only [paste, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Category.id_comp, Category.comp_id, Category.assoc]
  change E₂.map (H.map f) ≫ outer.hom.app (R.obj x) ≫ Q.map (right.hom.app x) =
    outer.hom.app (L.obj x) ≫ Q.map (left.hom.app x) ≫ Q.map (semantic.hom.app (E₀.obj x))
  change E₁.map f ≫ right.hom.app x =
    left.hom.app x ≫ semantic.hom.app (E₀.obj x) at hx
  rw [← Category.assoc, hn, Category.assoc, ← Q.map_comp, hx, Q.map_comp]

/-- Precomposition of a lifted comparison agrees with the lift of the
precomposed semantic comparison, using the original first evaluation square. -/
theorem lift_whiskerLeft
    {V C : Type*} [Category* V] [Category* C] {E : V ⥤ C}
    {H : V ⥤ X} {Q : C ⥤ A} (outer : H ⋙ E₀ ≅ E ⋙ Q) :
    Functor.isoWhiskerLeft H (lift faithful left right semantic) =
      lift faithful (paste outer left) (paste outer right) (Functor.isoWhiskerLeft Q semantic) := by
  apply lift_unique
  apply Iso.ext
  apply NatTrans.ext
  funext x
  have hx := lift_app_paste faithful left right semantic (H.obj x)
  have hn := semantic.hom.naturality (outer.hom.app x)
  change M.map (outer.hom.app x) ≫ semantic.hom.app (Q.obj (E.obj x)) =
    semantic.hom.app (E₀.obj (H.obj x)) ≫ N.map (outer.hom.app x) at hn
  simp only [paste, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Category.id_comp, Category.comp_id]
  rw [← Category.assoc, hx, Category.assoc, ← hn, Category.assoc]

end SHIGURE.SemanticChanges.EvaluatedTransport
