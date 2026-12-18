import Formal.SHIGURE.Part4.DeformationsObstructions.MultiBilinear

/-! # The symmetric bilinear obstruction of Setting 12.15

## Implementation notes

The point gives the scalar action on the conormal dual and on the cokernel.
We first prove bilinearity in the dual, where evaluation on relations detects
equality. Evaluation on a relation need not descend to the cokernel. Currying
the projected map over k gives the linear maps whose ranges occur in the
indeterminacy subspace of Theorem 12.16.
-/

noncomputable section
namespace SHIGURE.Mixed
universe u
open Algebra
variable {k A ι : Type u} [CommRing k] [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] (S : Generators k A ι) [Fintype ι]

/-- In Setting 12.15, addition of tangent directions adds the mixed
coefficients on every relation of the chosen finite presentation. -/
theorem binary_add_left (u v w : Tangent S) :
    binary S (u + v) w = binary S u w + binary S v w := by
  apply read_ext
  intro x
  change read S (binary S (u + v) w) x =
    read S (binary S u w) x + read S (binary S v w) x
  rw [binary_apply, binary_apply, binary_apply]
  exact ((symmetric (center S) x.val).second w.val).add u.val v.val

/-- Homogeneity of the polynomial coefficient in Setting 12.15 holds
over the base ring without dividing by two. -/
theorem binary_smul_left (r : k) (u v : Tangent S) :
    binary S (r • u) v = r • binary S u v := by
  apply read_ext
  intro x
  change read S (binary S (r • u) v) x = r * read S (binary S u v) x
  rw [binary_apply, binary_apply]
  exact ((symmetric (center S) x.val).second v.val).scale r u.val

/-- Symmetry in Setting 12.15 gives additivity in the direction varied
by a change of pair correction in Theorem 12.16. -/
theorem binary_add_right (u v w : Tangent S) :
    binary S u (v + w) = binary S u v + binary S u w := by
  rw [binary_swap S u (v + w), binary_add_left, binary_swap S v u, binary_swap S w u]

/-- Symmetry in Setting 12.15 transports the scalar action to the second
tangent direction. -/
theorem binary_smul_right (r : k) (u v : Tangent S) :
    binary S u (r • v) = r • binary S u v := by
  rw [binary_swap S u (r • v), binary_smul_left, binary_swap S v u]

/-- The E-valued form of Setting 12.15 uses tangency in both slots to
obtain a functional on the conormal module. -/
def binaryMap : Tangent S →ₗ[k] Tangent S →ₗ[k] Functional S :=
  LinearMap.mk₂ k (binary S) (binary_add_left S) (binary_smul_left S)
    (binary_add_right S) (binary_smul_right S)

/-- Evaluation API for Setting 12.15, exposing the representative computed
from the uncorrected pair of tangent directions. -/
theorem binaryMap_apply (u v : Tangent S) :
    binaryMap S u v = binary S u v := rfl

/-- The mixed obstruction of Setting 12.15 projects the bilinear form
along the Jacobian cokernel map, restricted to the base scalars. -/
def mixed : Tangent S →ₗ[k] Tangent S →ₗ[k] Obstruction S :=
  (binaryMap S).compr₂ ((classOf S).restrictScalars k)

/-- Evaluation API for Setting 12.15, identifying the mixed obstruction
with the class used in the pair lifting criterion of Theorem 12.16. -/
theorem mixed_apply (u v : Tangent S) :
    mixed S u v = classOf S (binary S u v) := rfl

/-- The mixed obstruction of Setting 12.15 is independent of the order
of the two tangent directions, including in characteristic two. -/
theorem mixed_swap (u v : Tangent S) : mixed S u v = mixed S v u := by
  rw [mixed_apply, mixed_apply, binary_swap S u v]

end SHIGURE.Mixed
