import Formal.SHIGURE.Part4.FragmentsGlobalization.SolutionConditions

/-! # Successive choices for countable inverse systems in Theorem 13.3 -/

noncomputable section
namespace SHIGURE.Solutions
universe u v w t r z
open CategoryTheory Limits Opposite
variable (F : ℕᵒᵖ ⥤ Type v)

/-- One adjacent transition in the given diagram. -/
def step (n : ℕ) : F.obj (op (n+1)) → F.obj (op n) :=
  F.map (homOfLE (Nat.le_succ n)).op

/-- An initial value and surjectivity between neighbors suffice.
Countable dependent choice would suffice for one chain. Here classical
choice first supplies a right inverse on the entire target of each step.
The recursion using these functions is over the natural numbers. -/
theorem choose_chain (onto : ∀ n, Function.Surjective (step F n)) (x : F.obj (op 0)) :
    ∃ a : ∀ n : ℕ, F.obj (op n), a 0 = x ∧ ∀ n, step F n (a (n+1)) = a n := by
  choose lift back using onto
  let a : ∀ n : ℕ, F.obj (op n) :=
    Nat.rec (motive := fun n => F.obj (op n)) x lift
  exact ⟨a,rfl,fun n => back n (a n)⟩

/-- Adjacent equations imply all the comparison equations. -/
theorem descend {a : ∀ n : ℕ, F.obj (op n)} (h : ∀ n, step F n (a (n+1)) = a n)
    {i j : ℕ} (e : i ≤ j) :
    F.map (homOfLE e).op (a j) = a i := by
  induction e with
  | refl =>
    rw [show (homOfLE (le_refl i)).op = 𝟙 (op i) from Subsingleton.elim _ _,F.map_id]
    rfl
  | @step j e ih =>
    rw [show (homOfLE (Nat.le_succ_of_le e)).op =
        (homOfLE (Nat.le_succ j)).op ≫ (homOfLE e).op from Subsingleton.elim _ _,F.map_comp]
    change F.map _ (step F j (a (j+1))) = _
    rw [h,ih]

end SHIGURE.Solutions
