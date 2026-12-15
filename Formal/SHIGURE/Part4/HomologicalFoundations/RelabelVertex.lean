import Formal.SHIGURE.Part4.HomologicalFoundations.RelabelAction

/-! # Splitting the augmented vertex in the original resolution (C.1) -/

noncomputable section
namespace SHIGURE.Transitivity.Relabel
open PolynomialResolution CategoryTheory
universe u
variable {k : Type u} [CommRing k] {A : CommAlgCat.{u} k}

open Third
variable {B : CommAlgCat.{u} k} (f : B →ₐ[k] A) (i : ℕ)

/-- The extra degeneracy on sets splits the augmentation to A. -/
theorem split_label (x : A) :
    (pair f i 1).aug (name (target f i) 0 x) = x := by
  change pull (target f i) (empty 1) (name (target f i) 0 x) = x
  erw [augmentation_eval, evaluate_name]

/-- The section in each new polynomial degree comes from a map
on the underlying sets of the original algebras. -/
def split (n : ℕ) : layer (basePoint A) (n+1) ⟶ layer (pair f i 1) (n+1) :=
  bySet _ _ (name (target f i) 0) (split_label f i) n

/-- The original augmentation splits as a tower map after free extension. -/
theorem split_lift (n : ℕ) :
    split f i n ≫ lift (toPoint (pair f i 1)) (n+1) = 𝟙 (layer (basePoint A) (n+1)) := by
  rw [lift_eq, split, bySet_comp, ← bySet_id]
  exact bySet_congr (split_label f i)

/-- This section acts on absolute forms even when the underlying
extra degeneracy cannot be induced by an algebra map. -/
theorem split_example [Nontrivial A] (n : ℕ) :
    (Tower.absolute A).map (split f i n) ≫
      (Tower.absolute A).map (lift (toPoint (pair f i 1)) (n+1)) = 𝟙 _ ∧
    ¬ ∃ s : A →ₐ[k] (pair f i 1).Q, ∀ x, s x = name (target f i) 0 x := by
  constructor
  · rw [← Functor.map_comp, split_lift, CategoryTheory.Functor.map_id]
  · rintro ⟨s, hs⟩
    letI : Nontrivial (stage B i) :=
      ⟨⟨0, 1, fun e => zero_ne_one (α := A) (by
        simpa using congrArg (firstAug f i) e)⟩⟩
    exact name_zero_ne (target f i) 0 ((hs 0).symm.trans (map_zero s))

end SHIGURE.Transitivity.Relabel
