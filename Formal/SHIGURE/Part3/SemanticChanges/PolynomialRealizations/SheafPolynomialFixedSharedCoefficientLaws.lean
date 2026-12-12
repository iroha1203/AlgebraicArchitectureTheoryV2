import Formal.SHIGURE.Part3.SemanticChanges.CatPseudofunctorOfPointwiseComparisons

/-! # Pointwise laws of the contravariant coefficient action

## Implementation notes

For Theorem 7.7 we state the three equations over the original base category.
This keeps transports along the base laws visible and lets the same equations
be used before and after specializing to a strict fiber. Opposites enter only
when constructing the Mathlib pseudofunctor.
-/

universe b bh u v
noncomputable section
namespace SHIGURE.SemanticChanges
open CategoryTheory CategoryTheory.Bicategory Opposite
variable {B : Type b} [Category.{bh} B]

/-- Pointwise associativity with its base transport.
API for the coefficient action of Construction 7.4. The functors and cells
are abstract here and are supplied by rootedCoefficientTotalPseudofunctor. -/
def CoeffAssoc (C : B → Type u) [∀ i, Category.{v} (C i)]
    (F : ∀ {i j : B}, (j ⟶ i) → (C i ⥤ C j))
    (tower : ∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j), F f ⋙ F g ≅ F (g ≫ f))
    {i j k l : B} (f : j ⟶ i) (g : k ⟶ j) (h : l ⟶ k) (X : C i) : Prop :=
      (F h).map ((tower f g).hom.app X) ≫ (tower (g ≫ f) h).hom.app X ≫
        eqToHom (congrArg (fun a : l ⟶ i => (F a).obj X) (Category.assoc h g f).symm) =
      (tower g h).hom.app ((F f).obj X) ≫ (tower f (h ≫ g)).hom.app X

/-- The first identity transport.
API for the coefficient action of Construction 7.4. The functors and cells
are abstract here and are supplied by rootedCoefficientTotalPseudofunctor. -/
def CoeffLeft (C : B → Type u) [∀ i, Category.{v} (C i)]
    (F : ∀ {i j : B}, (j ⟶ i) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j), F f ⋙ F g ≅ F (g ≫ f))
    {i j : B} (f : j ⟶ i) (X : C i) : Prop :=
      (tower (𝟙 i) f).hom.app X ≫
          eqToHom (congrArg (fun a : j ⟶ i => (F a).obj X) (Category.comp_id f)) =
        (F f).map ((unit i).hom.app X)

/-- The last identity transport.
API for the coefficient action of Construction 7.4. The functors and cells
are abstract here and are supplied by rootedCoefficientTotalPseudofunctor. -/
def CoeffRight (C : B → Type u) [∀ i, Category.{v} (C i)]
    (F : ∀ {i j : B}, (j ⟶ i) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j), F f ⋙ F g ≅ F (g ≫ f))
    {i j : B} (f : j ⟶ i) (X : C i) : Prop :=
      (tower f (𝟙 j)).hom.app X ≫
          eqToHom (congrArg (fun a : j ⟶ i => (F a).obj X) (Category.id_comp f)) =
        (unit j).hom.app ((F f).obj X)

/-- Assemble the three equations in the original variance.
API for the coefficient action of Construction 7.4. The functors and cells
are abstract here and are supplied by rootedCoefficientTotalPseudofunctor. -/
def coeffAction (C : B → Type u) [∀ i, Category.{v} (C i)]
    (F : ∀ {i j : B}, (j ⟶ i) → (C i ⥤ C j))
    (unit : ∀ i : B, F (𝟙 i) ≅ 𝟭 (C i))
    (tower : ∀ {i j k : B} (f : j ⟶ i) (g : k ⟶ j), F f ⋙ F g ≅ F (g ≫ f))
    (assoc : ∀ {i j k l : B} (f : j ⟶ i) (g : k ⟶ j) (h : l ⟶ k) (X : C i),
      CoeffAssoc C (@F) (@tower) f g h X)
    (left : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffLeft C (@F) unit (@tower) f X)
    (right : ∀ {i j : B} (f : j ⟶ i) (X : C i), CoeffRight C (@F) unit (@tower) f X) :
    Pseudofunctor (LocallyDiscrete Bᵒᵖ) Cat.{v,u} :=
  catPseudofunctorOfPointwiseComparisons (fun i : Bᵒᵖ => Cat.of (C i.unop))
    (fun f => F f.unop) (fun i => unit i.unop) (fun f g => tower f.unop g.unop)
    (fun f g h X => assoc f.unop g.unop h.unop X)
    (fun f X => left f.unop X) (fun f X => right f.unop X)

end SHIGURE.SemanticChanges
