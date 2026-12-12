import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Products.Basic

/-! # Keeping the translation index through coefficient changes

## Implementation notes

In Definition 8.5 a comparison includes its translation arrow. Distinct
arrows can act identically on the underlying diagrams. For Theorem 8.6
we therefore retain the index category alongside the coherent diagram
family, so the two projections together detect the original comparison.

The index category is independent of the coefficient base. Its objects
and arrows are carried by the identity functor, and each comparison of
coefficient maps has identity index component. Taking products of the
natural transformations directly preserves these formulas definitionally.
-/

universe b h i hi u v
noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

variable {C : Type b} [Category.{h} C] (I : Type i) [Category.{hi} I]
    (G : Pseudofunctor (LocallyDiscrete C) Cat.{v,u})

/-- The coefficient family of Theorem 8.6 with the translation category
of Definition 8.5 retained. Coherence in the second projection is exactly
that of G and only the identity laws are needed in the first projection. -/
def withConstantIndex : Pseudofunctor (LocallyDiscrete C) Cat.{max hi v, max i u} where
  obj a := Cat.of (I × G.obj a)
  map f := ((𝟭 I).prod (G.map f).toFunctor).toCatHom
  map₂ η := (NatTrans.prod (𝟙 (𝟭 I)) (G.map₂ η).toNatTrans).toCatHom₂
  mapId a := Cat.Hom.isoMk (NatIso.prod (Iso.refl (𝟭 I)) (Cat.Hom.toNatIso (G.mapId a)))
  mapComp f g := Cat.Hom.isoMk (NatIso.prod (Iso.refl (𝟭 I)) (Cat.Hom.toNatIso (G.mapComp f g)))
  map₂_id f := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Prod.ext rfl (congrArg (fun η => η.toNatTrans.app x.2) (G.map₂_id f))
  map₂_comp η θ := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    exact Prod.ext (Category.id_comp (𝟙 x.1)).symm
      (congrArg (fun p => p.toNatTrans.app x.2) (G.map₂_comp η θ))
  map₂_whisker_left f := by
    intro g h η
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Prod.ext
    · change 𝟙 x.1 = 𝟙 x.1 ≫ 𝟙 x.1 ≫ 𝟙 x.1
      simp
    · exact congrArg (fun p => p.toNatTrans.app x.2) (G.map₂_whisker_left f η)
  map₂_whisker_right η g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Prod.ext
    · change 𝟙 x.1 = 𝟙 x.1 ≫ 𝟙 x.1 ≫ 𝟙 x.1
      simp
    · exact congrArg (fun p => p.toNatTrans.app x.2) (G.map₂_whisker_right η g)
  map₂_associator f g h := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Prod.ext
    · change 𝟙 x.1 = 𝟙 x.1 ≫ 𝟙 x.1 ≫ 𝟙 x.1 ≫ 𝟙 x.1 ≫ 𝟙 x.1
      simp
    · exact congrArg (fun p => p.toNatTrans.app x.2) (G.map₂_associator f g h)
  map₂_left_unitor f := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Prod.ext
    · change 𝟙 x.1 = 𝟙 x.1 ≫ 𝟙 x.1 ≫ 𝟙 x.1
      simp
    · exact congrArg (fun p => p.toNatTrans.app x.2) (G.map₂_left_unitor f)
  map₂_right_unitor f := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext x
    apply Prod.ext
    · change 𝟙 x.1 = 𝟙 x.1 ≫ 𝟙 x.1 ≫ 𝟙 x.1
      simp
    · exact congrArg (fun p => p.toNatTrans.app x.2) (G.map₂_right_unitor f)

/-- At the identity coefficient change in Theorem 8.6 each translation
of Definition 8.5 receives the identity arrow alongside the given unit. -/
theorem withConstantIndex_unit (a : C) (x : I × G.obj ⟨a⟩) :
    ((withConstantIndex I G).mapId ⟨a⟩).hom.toNatTrans.app x =
      (𝟙 x.1, (G.mapId ⟨a⟩).hom.toNatTrans.app x.2) := rfl

/-- Comparing two successive changes with their composite in Theorem 8.6
keeps the translation of Definition 8.5 and the entire compositor of G. -/
theorem withConstantIndex_composition {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (x : I × G.obj ⟨a⟩) :
    ((withConstantIndex I G).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x =
      (𝟙 x.1, (G.mapComp f.toLoc g.toLoc).hom.toNatTrans.app x.2) := rfl

end SHIGURE.ConstrainedChanges
