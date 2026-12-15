import Formal.SHIGURE.Part4.HomologicalFoundations.PolynomialSimplex

/-!
# Faces and degeneracies on generators (C.1)

Implementation notes. The first face evaluates a polynomial. Passing a
later face or degeneracy through the outermost name lowers its index.
The first degeneracy doubles the outermost name.
-/

noncomputable section
namespace SHIGURE.PolynomialResolution
open CategoryTheory
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
  {m n : ℕ}

/-- A face that removes the outermost layer evaluates the given variable. -/
private theorem pull_eval (f : Fin n →o Fin (n+1))
    (h : ∀ j, j ≤ n → cut f j = j) (x : stage A n) :
    pull A f (name A n x) = x := by
  have he : act A (cut f) (cut_zero f) n n (h n le_rfl) = AlgHom.id _ _ :=
    (act_congr A _ (d := OrderHom.id) rfl _ rfl h).trans (act_id A n)
  rw [pull, act_name_of_eq A _ (h n le_rfl), he, names_refl]
  rfl

/-- Passing the outermost name through a map that preserves the first layer. -/
private theorem pull_shift (f : Fin (m+1) →o Fin (n+1)) (g : Fin m →o Fin n)
    (h : ∀ j, j ≤ n → cut f j = cut g j) (x : stage A n) :
    pull A f (name A n x) = name A m (pull A g x) := by
  have ht := (h n le_rfl).trans (cut_top g)
  have he : act A (cut f) (cut_zero f) n m ht = pull A g :=
    act_congr A _ _ _ _ h
  rw [pull, act_name_of_eq A _ ht, he]
  exact Nat.leRecOn_succ' (C := fun r => stage A r) (next := fun {_} y => name A _ y) _

/-- The first face evaluates the outermost polynomial. -/
theorem first_face (n : ℕ) :
    pull A (SimplexCategory.δ (0 : Fin (n+2))).toOrderHom = evaluate A (n+1) := by
  apply stage_ext
  intro x
  erw [evaluate_name]
  exact pull_eval A _ (cut_delta_zero n) x

/-- The degree-zero augmentation evaluates the polynomial at its labels. -/
theorem augmentation_eval : pull A (empty 1) = evaluate A 0 := by
  apply stage_ext
  intro x
  rw [evaluate_name]
  apply pull_eval
  intro j hj
  exact le_antisymm ((cut_le _ _).trans (Nat.zero_le j)) (hj.trans (Nat.zero_le _))

/-- Passing the second face through the first extra degeneracy gives the augmentation. -/
theorem second_face (x : stage A 1) :
    pull A (SimplexCategory.δ (1 : Fin 2)).toOrderHom (name A 1 x) =
      name A 0 (pull A (empty 1) x) := by
  apply pull_shift
  intro j hj
  exact (cut_delta_one j hj).trans (Nat.eq_zero_of_le_zero (cut_le _ _)).symm

/-- The noninitial faces act recursively on the labels. -/
theorem face_name (n : ℕ) (i : Fin (n+2)) (x : stage A (n+2)) :
    pull A (SimplexCategory.δ i.succ).toOrderHom (name A (n+2) x) =
      name A (n+1) (pull A (SimplexCategory.δ i).toOrderHom x) :=
  pull_shift A _ _ (cut_delta_succ n i) x

/-- Noninitial degeneracies insert names in the polynomial labels. -/
theorem degeneracy_name (n : ℕ) (i : Fin (n+1)) (x : stage A (n+1)) :
    pull A (SimplexCategory.σ i.succ).toOrderHom (name A (n+1) x) =
      name A (n+2) (pull A (SimplexCategory.σ i).toOrderHom x) :=
  pull_shift A _ _ (cut_sigma_succ n i) x

/-- The first degeneracy doubles the outermost name. -/
theorem first_degeneracy (n : ℕ) (x : stage A n) :
    pull A (SimplexCategory.σ (0 : Fin (n+1))).toOrderHom (name A n x) =
      name A (n+1) (name A n x) := by
  let f : Fin (n+2) →o Fin (n+1) := (SimplexCategory.σ (0 : Fin (n+1))).toOrderHom
  have ht : cut f n = n := cut_sigma_zero n n le_rfl
  have he : act A (cut f) (cut_zero f) n n ht = AlgHom.id _ _ :=
    (act_congr A _ (d := OrderHom.id) rfl _ rfl (cut_sigma_zero n)).trans (act_id A n)
  change pull A f (name A n x) = _
  rw [pull, act_name_of_eq A _ ht, he, names_succ A (Nat.le_succ n), names_succ A le_rfl,
    names_refl]
  rfl

end SHIGURE.PolynomialResolution
