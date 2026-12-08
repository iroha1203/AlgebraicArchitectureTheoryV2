import Formal.SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfPointwiseComparisons

/-! # Assemble a Cat-valued pseudofunctor directly from its comparison laws -/

universe u v b bh

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type b} [Category.{bh} B]

/-- Read the genuine triangle and associativity isomorphisms at a model and
use the existing pointwise comparison constructor. -/
def catPseudofunctorOfIsomorphismComparisons
    (C : B → Cat.{v,u}) (F : ∀ {i j : B}, (i ⟶ j) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : i ⟶ j) (g : j ⟶ k), F f ⋙ F g ≅ F (f ≫ g))
    (assoc : ∀ {i j k l : B} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l),
      (Functor.isoWhiskerRight (tower f g) (F h) ≪≫ tower (f ≫ g) h) ≪≫
          eqToIso (congrArg (fun a : i ⟶ l => F a) (Category.assoc f g h)) =
        Functor.associator (F f) (F g) (F h) ≪≫
          (Functor.isoWhiskerLeft (F f) (tower g h) ≪≫ tower f (g ≫ h)))
    (left : ∀ {i j : B} (f : i ⟶ j),
      tower (𝟙 i) f ≪≫ eqToIso (congrArg (fun a : i ⟶ j => F a) (Category.id_comp f)) =
        Functor.isoWhiskerRight (unit i) (F f) ≪≫ Functor.leftUnitor (F f))
    (right : ∀ {i j : B} (f : i ⟶ j),
      tower f (𝟙 j) ≪≫ eqToIso (congrArg (fun a : i ⟶ j => F a) (Category.comp_id f)) =
        Functor.isoWhiskerLeft (F f) (unit j) ≪≫ Functor.rightUnitor (F f)) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,u} := by
  refine catPseudofunctorOfPointwiseComparisons C F unit tower ?_ ?_ ?_
  · intro i j k l f g h X
    simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, eqToIso.hom, eqToHom_app, Category.id_comp, Category.assoc] using
      congrArg (fun e => e.hom.app X) (assoc f g h)
  · intro i j f X
    calc
      _ = (F f).map ((unit i).hom.app X) ≫ 𝟙 ((F f).obj X) := by
        simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
          Functor.whiskerRight_app, Functor.leftUnitor_hom_app, eqToIso.hom, eqToHom_app] using
          congrArg (fun e => e.hom.app X) (left f)
      _ = _ := Category.comp_id _
  · intro i j f X
    calc
      _ = (unit j).hom.app ((F f).obj X) ≫ 𝟙 ((F f).obj X) := by
        simpa only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
          Functor.whiskerLeft_app, Functor.rightUnitor_hom_app, eqToIso.hom, eqToHom_app] using
          congrArg (fun e => e.hom.app X) (right f)
      _ = _ := Category.comp_id _

end SHIGURE.SemanticChanges
