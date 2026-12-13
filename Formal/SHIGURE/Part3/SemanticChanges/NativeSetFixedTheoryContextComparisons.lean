import Formal.SHIGURE.Part3.SemanticChanges.NativeSetFixedTheoryContextTotal

/-! # Supported context restriction on all raw fixed-theory comparisons -/

universe u j h

noncomputable section

namespace SHIGURE.SemanticChanges.NativeSetFixedTheory

open CategoryTheory SetTheory

/-- Given objectwise comparison isomorphisms, conjugate mapped arrows to lift the semantic
restriction functor to the induced categories in Theorem 7.6. -/
private def liftObjectComparison {C E : Type*} [Category* C] [Category* E]
    {X Y : Type*} (p : X → C) (q : Y → E) (L : C ⥤ E) (obj : X → Y)
    (e : ∀ X, q (obj X) ≅ L.obj (p X)) :
    InducedCategory C p ⥤ InducedCategory E q where
  obj := obj
  map {X Y} g := InducedCategory.homMk ((e X).hom ≫ L.map g.hom ≫ (e Y).inv)
  map_id X := by
    apply InducedCategory.hom_ext
    change (e X).hom ≫ L.map (𝟙 (p X)) ≫ (e X).inv = 𝟙 _
    rw [L.map_id, Category.id_comp, Iso.hom_inv_id]
  map_comp {X Y Z} g h := by
    apply InducedCategory.hom_ext
    change (e X).hom ≫ L.map (g.hom ≫ h.hom) ≫ (e Z).inv =
      ((e X).hom ≫ L.map g.hom ≫ (e Y).inv) ≫ ((e Y).hom ≫ L.map h.hom ≫ (e Z).inv)
    simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]

/-- Use cancellation in the conjugated arrow map to make the given object comparisons natural for
evaluation in Theorem 7.6. -/
private def liftObjectComparisonIso {C E : Type*} [Category* C] [Category* E]
    {X Y : Type*} (p : X → C) (q : Y → E) (L : C ⥤ E) (obj : X → Y)
    (e : ∀ X, q (obj X) ≅ L.obj (p X)) :
    liftObjectComparison p q L obj e ⋙ inducedFunctor q ≅ inducedFunctor p ⋙ L :=
  NatIso.ofComponents e (by
    intro X Y g
    change ((e X).hom ≫ L.map g.hom ≫ (e Y).inv) ≫ (e Y).hom = (e X).hom ≫ L.map g.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- When object comparisons come from equalities and the functors agree, identify the lifted
evaluation square with equality transport in Theorem 7.6. -/
private theorem liftObjectComparisonIso_eqToIso {C E : Type*} [Category* C] [Category* E]
    {X Y : Type*} (p : X → C) (q : Y → E) (L : C ⥤ E) (obj : X → Y)
    (h : ∀ X, q (obj X) = L.obj (p X))
    (same : liftObjectComparison p q L obj (fun X => eqToIso (h X)) ⋙ inducedFunctor q =
      inducedFunctor p ⋙ L) :
    liftObjectComparisonIso p q L obj (fun X => eqToIso (h X)) = eqToIso same := by
  apply Iso.ext
  apply NatTrans.ext
  funext X
  rw [eqToIso.hom, eqToHom_app]
  rfl

namespace Retained

variable {K : Signature.{u}} {J : Type j} [Category.{h} J]
variable {S : ChosenInterpretations.{u} J} {U V : S.ClosedContextFamily} {inside : U ≤ V}
variable (R : Retained (K := K) S U V inside) (D : Structure K)

/-- Restriction of an arbitrary original primitive change reads back the
actual transported fixed Hom and retains each of its primitive equations. -/
def restrictRaw (X : RawChange R.large D) : RawChange R.small D :=
  (rawArrowEquiv R.small D).symm ((R.contextTotal D).mapArrow.obj (arrow R.large D X))

/-- The complete restricted raw change evaluates to the actual context image. -/
theorem restrictRaw_arrow (X : RawChange R.large D) :
    arrow R.small D (R.restrictRaw D X) = (R.contextTotal D).mapArrow.obj (arrow R.large D X) :=
  (rawArrowEquiv R.small D).apply_symm_apply _

/-- Use equality of the restricted whole arrows to obtain the object comparison in the core for the
evaluation square of Theorem 7.6. -/
private def restrictRawObjIso (X : RawGroupoid R.large D) :
    (rawEvaluation R.small D).obj (R.restrictRaw D X) ≅
      (mapChanges (R.contextTotal D)).obj ((rawEvaluation R.large D).obj X) :=
  eqToIso (congrArg Core.mk (R.restrictRaw_arrow D X))

/-- Every actual comparison, including nonidentity α and β, acts on the retained raw objects. -/
def restrictRawGroupoid : RawGroupoid R.large D ⥤ RawGroupoid R.small D :=
  liftObjectComparison _ _ (mapChanges (R.contextTotal D)) (R.restrictRaw D) (R.restrictRawObjIso D)

/-- Evaluation of the entire primitive comparison groupoid commutes with actual supported context transport. -/
def restrictRawEvaluationIso :
    R.restrictRawGroupoid D ⋙ rawEvaluation R.small D ≅
      rawEvaluation R.large D ⋙ mapChanges (R.contextTotal D) :=
  liftObjectComparisonIso _ _ (mapChanges (R.contextTotal D)) (R.restrictRaw D) (R.restrictRawObjIso D)

/-- When the two original evaluation functors agree strictly, the existing
comparison is exactly the comparison induced by their equality. -/
theorem restrictRawEvaluationIso_of_eq
    (same : R.restrictRawGroupoid D ⋙ rawEvaluation R.small D =
      rawEvaluation R.large D ⋙ mapChanges (R.contextTotal D)) :
    R.restrictRawEvaluationIso D = eqToIso same :=
  liftObjectComparisonIso_eqToIso _ _ (mapChanges (R.contextTotal D)) (R.restrictRaw D)
    (fun X => congrArg Core.mk (R.restrictRaw_arrow D X)) same

end Retained
end SHIGURE.SemanticChanges.NativeSetFixedTheory
