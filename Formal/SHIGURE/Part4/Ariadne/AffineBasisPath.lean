import Formal.SHIGURE.Part4.Ariadne.AffineBasisTable
import Formal.SHIGURE.Part4.Ariadne.AffineLawPath

/-! # Evaluating a path by successive lookups in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}
variable (T : Edge V → A → A)

/-- A lookup per edge, irrespective of invertibility of the input tables. -/
def walk {x : V} : ∀ {y : V}, Quiver.Path x y → A → A
  | _, .nil => id
  | _, .cons a b => T ⟨_, _, b⟩ ∘ walk a

/-- The table produced by composition is the whole affine word. -/
theorem walk_table (p : Quiver.Path x y) :
    walk (table ∘ R) p = table (word R p) := by
  induction p with
  | nil => rw [walk, word_nil]; rfl
  | cons a b ih => rw [walk, ih, word_cons, table_mul]; rfl

/-- The suffix contribution of an arbitrary vector needs two lookups. -/
def carry (p : Quiver.Path x y) (a : A) := walk T p a - walk T p 0

/-- Compare with the transport of the actual affine composite. -/
theorem carry_table (p : Quiver.Path x y) (a : A) :
    carry (table ∘ R) p a = (word R p).linear a := by
  rw [carry, walk_table, difference]

/-- This also computes the original transport (11.1) between kernels. -/
theorem carry_label (p : Quiver.Path x y) (a : (selection L R).A x) :
    carry (table ∘ R) p (label L R x a) = label L R y ((selection L R).rho p a) := by
  rw [transport, carry_table]

end SHIGURE.Ariadne.AffineTower
