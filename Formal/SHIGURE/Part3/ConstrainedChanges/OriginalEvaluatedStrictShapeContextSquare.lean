import Formal.SHIGURE.Part3.ConstrainedChanges.OriginalEvaluatedPresentationCounit

/-! # Shape and context interchange in the same coefficient-indexed strict displays -/

universe b hb p hp q hq r hr t ht v₀ hv₀ v₁ hv₁ u₀ hu₀ u₁ hu₁
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

section Cell
variable {B : Type b} [Category.{hb} B]
  {P : Pseudofunctor (LocallyDiscrete B) Cat.{hp,p}}
  {Q : Pseudofunctor (LocallyDiscrete B) Cat.{hq,q}}

/-- The source and target display categories can live in different
universes. The existing conversion to a mathlib strong transformation
requires one shared target Cat. This pointwise cell uses the existing
diagram-cell whiskering, vertical composition and inverse laws. -/
private structure DisplayCell (L R : FamilyComparison P Q) where
  iso : ∀ S, L.app S ≅ R.app S
  naturality : ∀ {S T : B} (f : S ⟶ T) (x : P.obj (.mk S)),
    (L.naturality f).hom.app x ≫ (Q.map f.toLoc).toFunctor.map ((iso S).hom.app x) =
      (iso T).hom.app ((P.map f.toLoc).toFunctor.obj x) ≫ (R.naturality f).hom.app x

/-- Paste two comparisons with a common middle family map, using their naturality to retain
coefficient compatibility in Theorem 8.12. -/
private def DisplayCell.trans {L M R : FamilyComparison P Q}
    (c : DisplayCell L M) (d : DisplayCell M R) : DisplayCell L R where
  iso S := c.iso S ≪≫ d.iso S
  naturality f x := originalDiagramCell_vertical L M R c.iso d.iso
    (fun {_ _} g y => c.naturality g y) (fun {_ _} g y => d.naturality g y) f x

/-- Reverse a display isomorphism and its naturality square to orient the target cancellation in
Theorem 8.12. -/
private def DisplayCell.symm {L R : FamilyComparison P Q}
    (c : DisplayCell L R) : DisplayCell R L where
  iso S := (c.iso S).symm
  naturality f x := originalDiagramCell_inverse L R c.iso
    (fun {_ _} g y => c.naturality g y) f x

variable {R : Pseudofunctor (LocallyDiscrete B) Cat.{hr,r}}

/-- Precompose the given display comparison with a family map to carry its coefficient naturality
through source restriction in Theorem 8.12. -/
private def DisplayCell.whiskerLeft (L : FamilyComparison P Q) {M N : FamilyComparison Q R}
    (c : DisplayCell M N) : DisplayCell (L.comp M) (L.comp N) where
  iso S := Functor.isoWhiskerLeft (L.app S) (c.iso S)
  naturality f x := originalDiagramCell_whiskerLeft L M N c.iso
    (fun {_ _} g y => c.naturality g y) f x

/-- Postcompose a display comparison with the remaining family map when pasting the presentation
counit in Theorem 8.12. -/
private def DisplayCell.whiskerRight {L M : FamilyComparison P Q} (N : FamilyComparison Q R)
    (c : DisplayCell L M) : DisplayCell (L.comp N) (M.comp N) where
  iso S := Functor.isoWhiskerRight (c.iso S) (N.app S)
  naturality f x := originalDiagramCell_whiskerRight L M N c.iso
    (fun {_ _} g y => c.naturality g y) f x

/-- Reassociate three composable family maps fiberwise to expose the restoration and evaluation pair
in Theorem 8.12. -/
private def DisplayCell.associator {T : Pseudofunctor (LocallyDiscrete B) Cat.{ht,t}}
    (L : FamilyComparison P Q) (M : FamilyComparison Q R)
    (N : FamilyComparison R T) : DisplayCell ((L.comp M).comp N) (L.comp (M.comp N)) where
  iso S := Functor.associator (L.app S) (M.app S) (N.app S)
  naturality f x := by
    simp only [FamilyComparison.comp, NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom,
      Functor.mapIso_hom, Functor.associator_hom_app, Functor.comp_obj, Functor.comp_map,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_comp,
      Category.id_comp, Category.comp_id, Category.assoc]

/-- Remove the identity family map left by counit cancellation while preserving coefficient
naturality in Theorem 8.12. -/
private def DisplayCell.rightUnitor (L : FamilyComparison P Q) :
    DisplayCell (L.comp (FamilyComparison.identity Q)) L where
  iso S := Functor.rightUnitor (L.app S)
  naturality f x := by
    simp only [FamilyComparison.comp, FamilyComparison.identity, NatIso.ofComponents_hom_app,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.rightUnitor_hom_app, Iso.refl_hom,
      NatTrans.id_app, Functor.id_obj, Functor.id_map, Functor.comp_obj,
      CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

end Cell

section OriginalStrictDisplayPasting
variable {B : Type b} [Category.{hb} B]
  {P : Pseudofunctor (LocallyDiscrete B) Cat.{hp,p}}
  (Q : Pseudofunctor (LocallyDiscrete B) Cat.{hq,q})
  {R : Pseudofunctor (LocallyDiscrete B) Cat.{hr,r}}
  (D : B → Cat.{hv₀,v₀}) (e : ∀ a, (D a : Type _) ≌ (Q.obj (.mk a) : Type _))
  (before : FamilyComparison P Q) (after : FamilyComparison Q R)

/-- Use the inverse fiber equivalences to restore the intervening display in the comparison of
Theorem 8.12. -/
private abbrev present := equivalentFiberRestoration Q D e
/-- Read the restored display through the forward fiber equivalences so the counit applies in
Theorem 8.12. -/
private abbrev evaluate := equivalentFiberEvaluation Q D e

/-- Cancel the common original evaluated presentation between two real transports. -/
private def originalDisplayCancellation :
    DisplayCell ((before.comp (present Q D e)).comp ((evaluate Q D e).comp after))
      (before.comp after) :=
  let restoration := present Q D e
  let evaluation := evaluate Q D e
  let reassociate := (DisplayCell.associator (before.comp restoration) evaluation after).symm.trans
    (DisplayCell.whiskerRight after (DisplayCell.associator before restoration evaluation))
  let counit :
      DisplayCell ((before.comp (restoration.comp evaluation)).comp after)
        ((before.comp (FamilyComparison.identity Q)).comp after) :=
    ⟨originalEvaluatedPresentationCounit Q D e before after,
      fun {_ _} f x => originalEvaluatedPresentationCounit_naturality Q D e before after f x⟩
  reassociate.trans (counit.trans (DisplayCell.whiskerRight after (DisplayCell.rightUnitor before)))

end OriginalStrictDisplayPasting

section ShapeContext
variable {B : Type b} [Category.{hb} B]
  {V : Pseudofunctor (LocallyDiscrete B) Cat.{hp,p}}
  {U : Pseudofunctor (LocallyDiscrete B) Cat.{hq,q}}
  (native : FamilyComparison V U)
  (V₀ : B → Cat.{hv₀,v₀}) (V₁ : B → Cat.{hv₁,v₁})
  (U₀ : B → Cat.{hu₀,u₀}) (U₁ : B → Cat.{hu₁,u₁})
  (eV₀ : ∀ S, (V₀ S : Type _) ≌ (V.obj (.mk S) : Type _))
  (eV₁ : ∀ S, (V₁ S : Type _) ≌ (V.obj (.mk S) : Type _))
  (eU₀ : ∀ S, (U₀ S : Type _) ≌ (U.obj (.mk S) : Type _))
  (eU₁ : ∀ S, (U₁ S : Type _) ≌ (U.obj (.mk S) : Type _))

/-- Evaluate the initial source display by its given equivalence to start both orders of restriction
in Theorem 8.12. -/
private abbrev oldV := equivalentFiberEvaluation V V₀ eV₀
/-- Read the restricted source display through its equivalence before applying the native context
map in Theorem 8.12. -/
private abbrev newV := equivalentFiberEvaluation V V₁ eV₁
/-- Restore the restricted source via the inverse equivalence to implement shape restriction before
context change in Theorem 8.12. -/
private abbrev restoreV := equivalentFiberRestoration V V₁ eV₁
/-- Restore the original target via the given equivalence when context change comes first in Theorem
8.12. -/
private abbrev oldU := equivalentFiberRestoration U U₀ eU₀
/-- Evaluate the original target display to cancel its restoration before the final shape
restriction in Theorem 8.12. -/
private abbrev oldUReader := equivalentFiberEvaluation U U₀ eU₀
/-- Use the new target equivalence to restore the common output of the two routes in Theorem 8.12.
-/
private abbrev newU := equivalentFiberRestoration U U₁ eU₁

/-- The source restriction followed by the shaped native comparison. -/
def originalStrictShapeThenContext :=
  ((oldV V₀ eV₀).comp (restoreV V₁ eV₁)).comp (((newV V₁ eV₁).comp native).comp (newU U₁ eU₁))

/-- The original native comparison followed by the target restriction. -/
def originalStrictContextThenShape :=
  (((oldV V₀ eV₀).comp native).comp (oldU U₀ eU₀)).comp
    ((oldUReader U₀ eU₀).comp (newU U₁ eU₁))

/-- Use the intermediate counits to compare shape restriction before and after the given context map
in Theorem 8.12. -/
private def originalStrictMixedShapeCell :
    DisplayCell (originalStrictShapeThenContext native V₀ V₁ U₁ eV₀ eV₁ eU₁)
      (originalStrictContextThenShape native V₀ U₀ U₁ eV₀ eU₀ eU₁) :=
  let a := oldV V₀ eV₀
  let b := newU U₁ eU₁
  let reassociate := DisplayCell.whiskerLeft (a.comp (restoreV V₁ eV₁))
    (DisplayCell.associator (newV V₁ eV₁) native b)
  let left := originalDisplayCancellation V V₁ eV₁ a (native.comp b)
  let right := originalDisplayCancellation U U₀ eU₀ (a.comp native) b
  reassociate.trans (left.trans ((DisplayCell.associator a native b).symm.trans right.symm))

/-- Both strict paths compare on exactly the same original evaluated
coefficient/context family. This acts on the actual displayed comparisons. -/
def originalStrictShapeContextSquare (S : B) :=
  (originalStrictMixedShapeCell native V₀ V₁ U₀ U₁ eV₀ eV₁ eU₀ eU₁).iso S

/-- The mixed strict comparison is natural at each original coefficient arrow. -/
theorem originalStrictShapeContextSquare_naturality {S T : B} (f : S ⟶ T)
    (x : (equivalentFiberFamily V V₀ eV₀).obj (.mk S)) :
    ((originalStrictShapeThenContext native V₀ V₁ U₁ eV₀ eV₁ eU₁).naturality f).hom.app x ≫
      ((equivalentFiberFamily U U₁ eU₁).map f.toLoc).toFunctor.map
        ((originalStrictShapeContextSquare native V₀ V₁ U₀ U₁ eV₀ eV₁ eU₀ eU₁ S).hom.app x) =
    (originalStrictShapeContextSquare native V₀ V₁ U₀ U₁ eV₀ eV₁ eU₀ eU₁ T).hom.app
      (((equivalentFiberFamily V V₀ eV₀).map f.toLoc).toFunctor.obj x) ≫
      ((originalStrictContextThenShape native V₀ U₀ U₁ eV₀ eU₀ eU₁).naturality f).hom.app x :=
  (originalStrictMixedShapeCell native V₀ V₁ U₀ U₁ eV₀ eV₁ eU₀ eU₁).naturality f x

end ShapeContext
end SHIGURE.ConstrainedChanges
end
