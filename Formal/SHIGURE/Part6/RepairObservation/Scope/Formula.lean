import Formal.SHIGURE.Part6.RepairObservation.Scope.Block
import Formal.SHIGURE.Part6.RepairObservation.Scope.Free

/-! # Formula (21.13) in any bases

## Implementation notes

The input set and the menu of linear forms remain those of the original
problem. Transport just the correction image and the image of the hidden
input space by the chosen residual coordinates. This avoids choosing
coordinates on a quotient, and exhibits why arbitrary choices of bases
give the same two costs.
-/

namespace SHIGURE.Correction

open Module LinearMap Matrix Query.Decision RepairCharts

variable {k V Y I : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup Y] [Module k Y] [AddCommGroup I] [Module k I]
  {N P W : Type*} [Fintype N] [DecidableEq N] [Finite P] [Finite W]
  (u : Basis N k V) (w : Basis P k Y) (i : Basis W k I)

/-- The coordinates of a correction or an input term are computed by
multiplication by the matrix used in (21.13). -/
theorem coordinates_comp (B : V →ₗ[k] Y) :
    w.equivFun.toLinearMap.comp B = (toMatrix u w B).mulVecLin.comp u.equivFun.toLinearMap :=
  LinearMap.ext fun v => (B.toMatrix_mulVec_repr u w v).symm

/-- The input displacements with known value zero correspond to the
kernel on all coordinate vectors, including dependent known rows. -/
theorem coordinates_kernel (L : V →ₗ[k] I) :
    L.ker.map u.equivFun.toLinearMap = (toMatrix u i L).mulVecLin.ker := by
  rw [← i.equivFun.ker_comp L, coordinates_comp u i L, ker_comp]
  exact Submodule.map_comap_eq_of_surjective u.equivFun.surjective _

/-- The hidden right hand sides in the stack of (21.13) correspond
exactly to the image computed on hidden original vectors. -/
theorem coordinates_hidden (B : V →ₗ[k] Y) (L : V →ₗ[k] I) :
    (L.ker.map B).map w.equivFun.toLinearMap =
      (toMatrix u i L).mulVecLin.ker.map (toMatrix u w B).mulVecLin := by
  rw [← Submodule.map_comp, coordinates_comp u w B, Submodule.map_comp, coordinates_kernel u i]

/-- The column space of the chosen correction matrix records exactly
the original allowed image in the chosen residual coordinates. -/
theorem coordinates_range (D : V →ₗ[k] Y) :
    D.range.map w.equivFun.toLinearMap = (toMatrix u w D).mulVecLin.range := by
  rw [← range_comp, coordinates_comp u w D, range_comp_of_range_eq_top _ u.equivFun.range]

variable {H M : Type*} [AddCommGroup H] [Module k H] [Fintype M] [DecidableEq M]
  (h : Basis M k H) (E : Correction k V H Y) (L : V →ₗ[k] I) (s : I)
  {x : {v // L v = s}} (sol : E.Solvable x.val)

local notation "Q" => (ask (fun v => L v = s) (fun f : Dual k V => f))
local notation "Dₘ" => (toMatrix h w E.D)
local notation "Bₘ" => (toMatrix u w E.B)
local notation "Lₘ" => (toMatrix u i L)

include sol

/-- Theorem 21.15, decision line of (21.13) for the original
adaptive rules and the block formed in any four bases. -/
theorem decision_count_matrix :
    adaptiveCount Q (fun v => E.Decision v.val) =
      (((fromBlocks Dₘ Bₘ 0 Lₘ).rank - (Dₘ).rank - (Lₘ).rank : ℕ) : ℕ∞) := by
  letI := u.finiteDimensional_of_finite
  letI := h.finiteDimensional_of_finite
  have dim := E.finrank_sup_direction L.ker
  rw [← w.equivFun.finrank_map_eq (E.D.range ⊔ L.ker.map E.B), Submodule.map_sup,
    coordinates_hidden u w i, coordinates_range h w] at dim
  have d : (Dₘ).rank = finrank k E.D.range := by
    rw [rank_eq_finrank_range_toLin _ w h, toLin_toMatrix]
  rw [E.decision_count_dual L s sol, fromBlocks_rank, dim, d]
  exact congrArg Nat.cast (by omega)

/-- Theorem 21.15, numerical line of (21.13). No coordinates or
dimension bound on the correction space are needed for this equality. -/
theorem numerical_count_matrix :
    adaptiveCount Q (fun v => E.Valid v.val) =
      (((fromRows Lₘ Bₘ).rank - (Lₘ).rank : ℕ) : ℕ∞) := by
  letI := u.finiteDimensional_of_finite
  rw [E.numerical_count_dual L s sol, range_comp, Submodule.range_subtype,
    ← w.equivFun.finrank_map_eq (L.ker.map E.B), coordinates_hidden u w i, fromRows_rank,
    Nat.add_sub_cancel_left]

end SHIGURE.Correction
