import Formal.SHIGURE.Part6.RepairObservation.Effective.Data
import Formal.SHIGURE.Part6.IntegerSmithNormalForm.AffineSystems

/-! # Preparing the affine input family of Theorem 21.34

## Implementation notes

The first class of instances permits a lattice with known equations
as well as a translated column space. The common input family is
processed before inspecting a scope. Its rank and consistency are
computed by the same reduction as in Lemma 21.24. The designated
equations may have different sizes at different scopes.
-/

namespace SHIGURE.Overwrite.Pareto

open Correction.Effective Matrix Smith

universe r j z
variable {R : Type r} [CommRing R] {n k l p m : ℕ}
  (L : Smith.System R l n k) (D : Mat R m p) (B : Mat R m n) (b : Fin m → R)

/-- Actual inputs before solving any known equation. -/
abbrev domain : Set (Fin n → R) := {v | L.Admits v}

/-- Equation (21.20) in the submitted coordinates. -/
abbrev equation : Correction R (Fin n → R) (Fin p → R) (Fin m → R) :=
  ⟨D.mulVecLin, B.mulVecLin, b⟩

/-- With no additional constraints, any finite list of generators
represents exactly its given translate. -/
theorem domain_unconstrained (x : Fin n → R) (T : Mat R n k) (v : Fin n → R) :
    v ∈ domain (⟨x, T, 0, 0⟩ : Smith.System R 0 n k) ↔
      ∃ u, v = x + T *ᵥ u :=
  ⟨fun h => h.1, fun h => ⟨h, Matrix.zero_mulVec _⟩⟩

variable [IsDomain R] [DecidableEq R] (σ : Strategy R)

/-- Generate a direction matrix after imposing the known constraints. -/
def atPoint (v₀ : Fin n → R) :
    Data R n p m (k - (L.form σ).diag.rank) :=
  ⟨D, B, b, v₀, L.directions σ⟩

omit [IsDomain R] in
/-- Preparation leaves the actual replacement equation unchanged. -/
theorem atPoint_equation (v₀ : Fin n → R) :
    (atPoint L D B b σ v₀).E = equation D B b := rfl

/-- Every input, including those with several parameter representations,
belongs to exactly the family passed on to the numerical solver. -/
theorem atPoint_family {v₀} (h : L.solve σ = some v₀) :
    (atPoint L D B b σ v₀).F = domain L := by
  ext v
  exact ((atPoint L D B b σ v₀).mem_F_iff v).trans
    (L.all_points σ (L.solve_some σ h) v).symm

/-- An empty input family and an inconsistent correction equation are
different cases. This test concerns the input alone. -/
theorem empty_domain_iff : L.solve σ = none ↔ domain L = ∅ := by
  rw [L.solve_none_iff, Set.eq_empty_iff_forall_notMem, not_exists]
  exact Iff.rfl

end SHIGURE.Overwrite.Pareto
