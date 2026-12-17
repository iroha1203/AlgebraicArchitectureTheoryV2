import Formal.SHIGURE.Part4.Ariadne.AffineTowerSelection
import Mathlib.Algebra.Group.Equiv.TypeTags
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The kernel at every vertex in Theorem 11.13

## Implementation notes

The repair complex uses the addition, actions and transport of
`Selection.A`. Replacing those coefficients with the input space
would require a separate comparison of complexes. Transferring
only the scalar action along `label` preserves these operations
and makes the calculation on the original space available via `line`.
-/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))

/-- Identify each correction with the original vector through
the action of the full vertical group. -/
def label (x : V) : (selection L R).A x ≃+ A :=
  ((selection L R).coordinates x).trans (kernel k A).symm.toAdditiveLeft

/-- The original vector is recovered by evaluation at zero. -/
theorem label_apply {x : V} (a : (selection L R).A x) :
    label L R x a = (show A ≃ᵃ[k] A from (selection L R).act a) 0 := rfl

/-- The action is precisely translation by the recovered vector. -/
theorem action {x : V} (a : (selection L R).A x) :
    (selection L R).act a = shift k (label L R x a) :=
  congrArg arrow (translate_vector ((selection L R).vertical a)).symm

/-- Recover the translation without any arbitrary choice. -/
theorem action_symm (x : V) (a : A) :
    (selection L R).act ((label L R x).symm a) = shift k a := rfl

/-- Transfer scalars along the additive equivalence, keeping
the original addition of the projection kernel. -/
scoped instance scalars (x : V) : Module k ((selection L R).A x) :=
  (label L R x).module k

/-- The actual correction space at each vertex is linearly
isomorphic to the input vector space. -/
def line (x : V) : (selection L R).A x ≃ₗ[k] A :=
  { label L R x with map_smul' := fun r a =>
      (label L R x).apply_symm_apply (r • label L R x a) }

/-- Finite dimensionality of every coefficient space required
for Theorem 11.7 is inherited from the input space. -/
theorem finite [FiniteDimensional k A] (x : V) :
    FiniteDimensional k ((selection L R).A x) :=
  (line L R x).symm.finiteDimensional

end SHIGURE.Ariadne.AffineTower
