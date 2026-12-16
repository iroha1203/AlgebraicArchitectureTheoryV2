import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsMaps

/-! # Recovery of all morphisms under the comparison of Theorem 10.3 -/

noncomputable section
namespace SHIGURE.CoeffPairs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat Opposite SchemeDescent
universe t u v a b
variable {C : Type u} [Category.{v} C] [HasPullbacks C]
  {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}}
  {X : C} {ι : Type t} {U : ι → C} {f : ∀ i, U i ⟶ X}
  [(F.toDescentData f).IsEquivalence] {A B : F.obj (.mk (op X))}

/-- The map induced by restriction is a bijection on full Hom sets. -/
def homEquiv (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a,b}) (f : ∀ i, U i ⟶ X)
    [(F.toDescentData f).IsEquivalence] (M N : F.obj (.mk (op X))) :
    (M ⟶ N) ≃ ((comparison F f).obj M ⟶ (comparison F f).obj N) :=
  (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (comparison F f)).homEquiv

/-- The forward direction is ordinary pullback on every patch. -/
theorem homEquiv_app (g : A ⟶ B) (i : ι) :
    ((extend F f).map (homEquiv F f A B g)).hom i =
      (F.map (f i).op.toLoc).toFunctor.map g := rfl

variable (m : (comparison F f).obj A ⟶ (comparison F f).obj B)

/-- Every original local map, with no invertibility assumption, is recovered. -/
theorem preimage_app (i : ι) :
    (F.map (f i).op.toLoc).toFunctor.map ((homEquiv F f A B).symm m) =
      ((extend F f).map m).hom i :=
  (homEquiv_app (f := f) _ i).symm.trans (congrArg
    (fun k => ((extend F f).map k).hom i) ((homEquiv F f A B).apply_symm_apply m))

/-- If each local map is invertible, the recovered arrow is invertible. -/
theorem preimage_isIso (h : ∀ i, IsIso (((extend F f).map m).hom i)) :
    IsIso ((homEquiv F f A B).symm m) := by
  have eq : (comparison F f).map ((homEquiv F f A B).symm m) = m :=
    (homEquiv F f A B).apply_symm_apply m
  haveI : IsIso ((comparison F f).map ((homEquiv F f A B).symm m)) := by
    rw [eq]
    exact (isIso_iff m).mpr h
  exact isIso_of_reflects_iso _ (comparison F f)

/-- The descended inverse pulls back to the inverse one started with. -/
theorem inverse_app (h : ∀ i, IsIso (((extend F f).map m).hom i)) (i : ι) :
    letI := preimage_isIso m h
    letI := h i
    (F.map (f i).op.toLoc).toFunctor.map (inv ((homEquiv F f A B).symm m)) =
      inv (((extend F f).map m).hom i) := by
  letI := preimage_isIso m h
  letI := h i
  apply (cancel_mono (((extend F f).map m).hom i)).mp
  rw [IsIso.inv_hom_id, ← preimage_app m, ← CategoryTheory.Functor.map_comp,
    IsIso.inv_hom_id, CategoryTheory.Functor.map_id]

end SHIGURE.CoeffPairs
