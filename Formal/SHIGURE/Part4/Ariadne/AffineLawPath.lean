import Formal.SHIGURE.Part4.Ariadne.AffineTowerTransport

/-! # Evaluating the typed words of Theorem 11.13

## Implementation notes

Use the free path evaluation of Setting 11.1 on the actual input
maps. The computation does not need the original edge family when
only the reference word is requested.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
variable {x y z : V}

/-- Evaluate each named edge as the specified affine map. -/
def operations : Operations (fun _ : V => point k A) := fun a => R a

/-- Compose the primitive maps in travel order, retaining their inverses. -/
def word (l : Quiver.Path x y) : A ≃ᵃ[k] A :=
  Operations.path (operations R) l

/-- The empty word is the identity operation. -/
theorem word_nil (x : V) : word R (Quiver.Path.nil : Quiver.Path x x) = 1 := rfl

/-- A step of evaluation postcomposes by the final edge. -/
theorem word_cons (a : Quiver.Path x y) (b : y ⟶ z) :
    word R (a.cons b) = R ⟨y, z, b⟩ * word R a := rfl

/-- Evaluation of the original path uses all the original operations. -/
theorem original_path (a : Quiver.Path x y) :
    Operations.path (selection L R).original a = word L a := rfl

/-- Reselection recovers the actual supplied reference word. -/
theorem reference_path (a : Quiver.Path x y) :
    (selection L R).path a = word R a := by
  have h : (selection L R).base = operations R := funext (base L R)
  exact congrArg (fun o => Operations.path o a) h

/-- Formula (11.1) is the linear part of the full affine composite. -/
theorem transport (a : Quiver.Path x y) (b : (selection L R).A x) :
    label L R y ((selection L R).rho a b) = (word R a).linear (label L R x b) := by
  apply (label L R y).eq_symm_apply.mp
  symm
  apply (selection L R).rho_unique a b
  rw [reference_path, action_symm, action]
  exact (move _ _).symm

end SHIGURE.Ariadne.AffineTower
