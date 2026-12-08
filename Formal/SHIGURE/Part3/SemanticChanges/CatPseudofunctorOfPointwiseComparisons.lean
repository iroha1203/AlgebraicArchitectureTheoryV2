import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Assemble Cat-valued comparisons using their objectwise equations -/

universe b bh u v

noncomputable section

namespace SHIGURE.SemanticChanges

open CategoryTheory CategoryTheory.Bicategory

variable {B : Type b} [Category.{bh} B]

/-- Assemble a Cat-valued pseudofunctor from the actual coefficient functors
and pointwise unit and tower equations, keeping the base index transports. -/
def catPseudofunctorOfPointwiseComparisons (C : B → Cat.{v,u})
    (F : ∀ {i j : B}, (i ⟶ j) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : i ⟶ j) (g : j ⟶ k), F f ⋙ F g ≅ F (f ≫ g))
    (assoc : ∀ {i j k l : B} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) (X : C i),
      (F h).map ((tower f g).hom.app X) ≫ (tower (f ≫ g) h).hom.app X ≫
        eqToHom (congrArg (fun a : i ⟶ l => (F a).obj X) (Category.assoc f g h)) =
      (tower g h).hom.app ((F f).obj X) ≫ (tower f (g ≫ h)).hom.app X)
    (left : ∀ {i j : B} (f : i ⟶ j) (X : C i),
      (tower (𝟙 i) f).hom.app X ≫
          eqToHom (congrArg (fun a : i ⟶ j => (F a).obj X) (Category.id_comp f)) =
        (F f).map ((unit i).hom.app X))
    (right : ∀ {i j : B} (f : i ⟶ j) (X : C i),
      (tower f (𝟙 j)).hom.app X ≫
          eqToHom (congrArg (fun a : i ⟶ j => (F a).obj X) (Category.comp_id f)) =
        (unit j).hom.app ((F f).obj X)) :
    Pseudofunctor (LocallyDiscrete B) Cat.{v,u} := by
  refine LocallyDiscrete.mkPseudofunctor C (fun f => (F f).toCatHom)
    (fun i => Cat.Hom.isoMk (unit i)) (fun f g => Cat.Hom.isoMk (tower f g).symm) ?_ ?_ ?_
  · intro i j k l f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    simp only [Cat.eqToHom_app]
    let t₁ := (F h).mapIso ((tower f g).app X)
    let t₂ := (tower (f ≫ g) h).app X
    let t₃ := (tower g h).app ((F f).obj X)
    let t₄ := (tower f (g ≫ h)).app X
    let w := eqToHom (congrArg (fun a : i ⟶ l => (F a).obj X) (Category.assoc f g h))
    have coherence : t₁.hom ≫ t₂.hom ≫ w = t₃.hom ≫ t₄.hom := assoc f g h X
    change t₂.inv ≫ t₁.inv ≫ 𝟙 _ ≫ t₃.hom ≫ t₄.hom = w
    calc
      _ = t₂.inv ≫ t₁.inv ≫ (t₃.hom ≫ t₄.hom) :=
        congrArg (fun a => t₂.inv ≫ t₁.inv ≫ a) (Category.id_comp _)
      _ = t₂.inv ≫ t₁.inv ≫ (t₁.hom ≫ t₂.hom ≫ w) :=
        congrArg (fun a => t₂.inv ≫ t₁.inv ≫ a) coherence.symm
      _ = w := by rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  · intro i j f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    simp only [Cat.eqToHom_app]
    let t := (tower (𝟙 i) f).app X
    let u := (F f).map ((unit i).hom.app X)
    let w := eqToHom (congrArg (fun a : i ⟶ j => (F a).obj X) (Category.id_comp f))
    have coherence : t.hom ≫ w = u := left f X
    change t.inv ≫ u ≫ 𝟙 _ = w
    calc
      _ = t.inv ≫ u := congrArg (fun a => t.inv ≫ a) (Category.comp_id u)
      _ = t.inv ≫ t.hom ≫ w := congrArg (fun a => t.inv ≫ a) coherence.symm
      _ = w := Iso.inv_hom_id_assoc t w
  · intro i j f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext X
    simp only [Cat.eqToHom_app]
    let t := (tower f (𝟙 j)).app X
    let u := (unit j).hom.app ((F f).obj X)
    let w := eqToHom (congrArg (fun a : i ⟶ j => (F a).obj X) (Category.comp_id f))
    have coherence : t.hom ≫ w = u := right f X
    change t.inv ≫ u ≫ 𝟙 _ = w
    calc
      _ = t.inv ≫ u := congrArg (fun a => t.inv ≫ a) (Category.comp_id u)
      _ = t.inv ≫ t.hom ≫ w := congrArg (fun a => t.inv ≫ a) coherence.symm
      _ = w := Iso.inv_hom_id_assoc t w

end SHIGURE.SemanticChanges
