import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Witness

/-! # Affine input from literal coordinate overlaps

Construction 20.21 as a source of the finite input of Proposition 20.26.

## Implementation notes

A shared coordinate is specified by one local position at each of the
two endpoints. Restriction is an explicitly computed submatrix of the
identity. This gives a way to build the input and interpret the returned
counterexample using just the original coordinate tables.
-/

namespace SHIGURE.LocalVisibility.Affine

open Matrix Smith
universe r i d v
variable {R : Type r} [CommRing R] {I : Type i} {E : Type d}

/-- The restriction to a finite list of shared coordinates. -/
def projection {m n : ℕ} (pick : Fin m → Fin n) : Mat R m n :=
  (1 : Mat R n n).submatrix pick (Equiv.refl _)

/-- The projection matrix reads precisely the named coordinates. -/
theorem projection_mulVec {m n : ℕ} (pick : Fin m → Fin n) (x : Fin n → R) :
    projection pick *ᵥ x = x ∘ pick := by
  rw [projection, Matrix.submatrix_mulVec_equiv, Matrix.one_mulVec]
  rfl

variable {n m p : I → ℕ} (S : ∀ i, System R (p i) (n i) (m i))
variable {w : E → ℕ} (left right : E → I)
variable (l : ∀ d, Fin (w d) → Fin (n (left d))) (r : ∀ d, Fin (w d) → Fin (n (right d)))

/-- Form the complete affine data, including both restriction matrices,
from the local systems and the endpoint positions of each shared entry. -/
def fromCoordinates : Data R I E where
  n := n
  m := m
  p := p
  system := S
  left := left
  right := right
  w := w
  first d := projection (l d)
  second d := projection (r d)

local notation "C" => fromCoordinates S left right l r

/-- The uncompressed test is literal agreement at every specified position. -/
theorem actual_iff_coordinates (x : ∀ i, (C).F i) :
    x ∈ (C).shared.actual (C).F ↔
      ∀ d k, (x (left d)).val.val (l d k) = (x (right d)).val.val (r d k) := by
  rw [Data.mem_actual]
  apply forall_congr'
  intro d
  change projection (l d) *ᵥ (x (left d)).val.val =
    projection (r d) *ᵥ (x (right d)).val.val ↔ _
  rw [projection_mulVec, projection_mulVec]
  exact funext_iff

variable {q : E → ℕ} (Q : ∀ d, Mat R (q d) (w d))

/-- The compressed test applies each selected matrix to the actual
restrictions in overlap order. -/
theorem published_iff_coordinates (x : ∀ i, (C).F i) :
    x ∈ (C).shared.published (C).F ((C).u Q) ↔
      ∀ d, Q d *ᵥ ((x (left d)).val.val ∘ l d) = Q d *ᵥ ((x (right d)).val.val ∘ r d) := by
  rw [Data.mem_published]
  apply forall_congr'
  intro d
  change Q d *ᵥ (projection (l d) *ᵥ (x (left d)).val.val) =
    Q d *ᵥ (projection (r d) *ᵥ (x (right d)).val.val) ↔ _
  rw [projection_mulVec, projection_mulVec]

/-- A returned false match cannot be the restrictions of any global
coordinate assignment. It suffices that each tested pair of positions
names the same global coordinate. -/
theorem badFamily_no_gluing {V : Type v} (label : ∀ i, Fin (n i) → V)
    (same : ∀ d k, label (left d) (l d k) = label (right d) (r d k))
    (x : (C).BadFamily Q) :
    ¬ ∃ z : V → R, ∀ i, (x.val i).val.val = z ∘ label i := by
  rintro ⟨z, hz⟩
  apply x.property.2
  apply (actual_iff_coordinates S left right l r _).mpr
  intro d k
  rw [hz, hz, Function.comp_apply, Function.comp_apply, same]

end SHIGURE.LocalVisibility.Affine
