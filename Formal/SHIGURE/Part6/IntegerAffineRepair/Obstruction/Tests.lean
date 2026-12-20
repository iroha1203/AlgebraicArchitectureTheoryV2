import Formal.SHIGURE.Part6.IntegerAffineRepair.Obstruction.Residues
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization

/-! # Feasibility from the actual residue observations

Theorem 21.25 for the integer input family of (21.14).

## Implementation notes

The classifier is defined on all residue vectors and is then restricted
to the observed image. An arbitrary indexing of a family is permitted in
the fiber test, so repeated descriptions of a lattice point are harmless.
The translated family needs only the free test at its origin and on its
direction submodule.
-/

namespace SHIGURE.IntegerAffineRepair.Obstruction

open Matrix Smith
variable {p q n : ℕ} (D : Mat ℤ q p) (B : Mat ℤ q n) (b₀ : Fin q → ℤ)

/-- On any family with zero free obstruction, equal observed residues give
the same solvability answer. -/
theorem residue_sufficient {X : Type*} (input : X → Fin n → ℤ)
    (hf : ∀ x, free D (b₀ + B *ᵥ input x) = 0) :
    Query.Sufficient (fun x => residueReading D B (input x))
      (fun x => ∃ h, D *ᵥ h = b₀ + B *ᵥ input x) := by
  intro x y hxy
  apply propext
  dsimp only at hxy ⊢
  rw [← passes_iff_feasible D B b₀ _ (hf x), ← passes_iff_feasible D B b₀ _ (hf y), hxy]

variable (v₀ : Fin n → ℤ) (N : Submodule ℤ (Fin n → ℤ))

/-- Evaluation on any member of the translated lattice uses just the
known residues of the offset and the linear residue observations. -/
theorem passes_on_translate (h₀ : free D (b₀ + B *ᵥ v₀) = 0)
    (hN : ∀ v ∈ N, free D (B *ᵥ v) = 0) (v : Fin n → ℤ) (hv : v - v₀ ∈ N) :
    passes D b₀ (residueReading D B v) = true ↔ ∃ h, D *ᵥ h = b₀ + B *ᵥ v := by
  apply passes_iff_feasible
  have h := (free_family_iff D B b₀ v₀ N).mpr ⟨h₀, hN⟩ _ hv
  rwa [add_comm v₀, sub_add_cancel] at h

/-- Theorem 21.25. Finite residue readings suffice for the whole family
under the two stated conditions on the free component. -/
theorem translated_sufficient (h₀ : free D (b₀ + B *ᵥ v₀) = 0)
    (hN : ∀ v ∈ N, free D (B *ᵥ v) = 0) :
    Query.Sufficient (fun v : {x // x - v₀ ∈ N} => residueReading D B v.val)
      (fun v => ∃ h, D *ᵥ h = b₀ + B *ᵥ v.val) := by
  apply residue_sufficient D B b₀ (fun v : {x // x - v₀ ∈ N} => v.val)
  intro v
  have h := (free_family_iff D B b₀ v₀ N).mpr ⟨h₀, hN⟩ _ v.property
  rwa [add_comm v₀, sub_add_cancel] at h

end SHIGURE.IntegerAffineRepair.Obstruction
