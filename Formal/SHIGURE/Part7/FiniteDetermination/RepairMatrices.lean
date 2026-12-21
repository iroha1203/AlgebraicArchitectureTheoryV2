import Formal.SHIGURE.Part6.IntegerSmithNormalForm.LatticeBasis
import Formal.SHIGURE.Part6.RepairObservation.Effective.Dual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation

/-! # Finite repair matrices and the reidentification equations (Theorem 23.2)

## Implementation notes

In (21.1) a correction is a vector in the allowed edge space. Its inclusion in
the whole edge space already records all fixed and forbidden edge conditions.
We use the joint equations in a vertex vector and a correction vector. The
second vector must equal the effect of the first on every edge after inclusion.
This computes both the permitted vertex vectors and their effects in one
elimination. Pinning both endpoints of a forbidden edge separately would lose
valid translations. Passing to the image of the vertex differential alone
would also lose stabilizers.

The block matrix uses `Fin.append` on ordered finite rows, keeping the `Fin`
index types accepted by the elimination of §19. Computing on unrestricted
matrices requires no solution, rank, basis of permitted labels or certificate
as input. Injectivity of the edge inclusion is used only to identify the
projected basis. It will follow from the original inclusion in (21.1).
-/

namespace SHIGURE.RepairMatrices

open Matrix Smith
universe u

/-- Theorem 23.2 uses finite input matrices for the restrictions and differentials of (21.1).
The dimensions count vertex, fixed vertex, ambient edge, permitted edge and face coordinates. -/
structure System (K : Type u) (v f e d m : ℕ) where
  /-- Restrict a vertex vector to its fixed coordinates. -/
  fixed : Mat K f v
  /-- The full degree-zero differential, including forbidden edges. -/
  incidence : Mat K e v
  /-- Include an allowed correction into the ambient edge array. -/
  embed : Mat K e d
  /-- The permitted degree-one differential of (21.1). -/
  D : Mat K m d

namespace System

variable {K : Type u} [Field K] {v f e d m : ℕ} (S : System K v f e d m)

/-- Reidentifications must vanish on the fixed part and have an allowed effect, as in (21.1). -/
def labels : Submodule K (Fin v → K) :=
  LinearMap.ker S.fixed.mulVecLin ⊓ (LinearMap.range S.embed.mulVecLin).comap S.incidence.mulVecLin

/-- The stabilizer on the original vertex coordinates in Theorem 23.2. -/
def stabilizer : Submodule K (Fin v → K) :=
  LinearMap.ker S.fixed.mulVecLin ⊓ LinearMap.ker S.incidence.mulVecLin

/-- The joint homogeneous system for the vertex vector and its effect on allowed edges. -/
def joint : Mat K (f + e) (v + d) :=
  Matrix.of (Fin.append
    (fun i => Fin.append (S.fixed i) (0 : Fin d → K))
    (fun j => Fin.append (S.incidence j) (-S.embed j)))

end System

namespace Test

variable (K : Type u) [Field K]

/-- A forbidden edge from vertex 1 to 0, a permitted one from fixed vertex 3 to 0,
and an isolated vertex 2. A face with identical words gives the zero row. -/
def network : System K 4 1 2 1 1 where
  fixed := Matrix.of fun _ => ![0, 0, 0, 1]
  incidence := Matrix.of ![![1, -1, 0, 0], ![1, 0, 0, -1]]
  embed := Matrix.of ![![0], ![1]]
  D := 0

/-- The same nonzero label at both ends of the forbidden edge is permitted by (21.1). -/
theorem equal_ends : ![1, 1, 0, 0] ∈ (network K).labels := by
  refine ⟨?_, ![1], ?_⟩
  · change (network K).fixed *ᵥ ![1, 1, 0, 0] = 0
    funext i
    simp [network, mulVec, dotProduct, Fin.sum_univ_four]
  · change (network K).embed *ᵥ ![1] = (network K).incidence *ᵥ ![1, 1, 0, 0]
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;>
      simp [network, mulVec, dotProduct, Fin.sum_univ_four]

/-- The forbidden edge rules out unequal endpoints even when the fixed vertex is zero. -/
theorem unequal_ends : ![1, 0, 0, 0] ∉ (network K).labels := by
  rintro ⟨_, y, hy⟩
  change (network K).embed *ᵥ y = (network K).incidence *ᵥ ![1, 0, 0, 0] at hy
  have bad := congrFun hy 0
  simp [network, mulVec, dotProduct, Fin.sum_univ_four] at bad

/-- The fixed component is an independent constraint on the same network. -/
theorem moving_fixed : ![0, 0, 0, 1] ∉ (network K).labels := by
  intro h
  have bad := congrFun (show (network K).fixed *ᵥ ![0, 0, 0, 1] = 0 from h.1) 0
  simp [network, mulVec, dotProduct, Fin.sum_univ_four] at bad

/-- A nonzero stabilizer survives despite its zero effect on all edges. -/
theorem isolated : ![0, 0, 1, 0] ∈ (network K).stabilizer ∧
    (![0, 0, 1, 0] : Fin 4 → K) ≠ 0 := by
  refine ⟨⟨?_, ?_⟩, fun h => ?_⟩
  · change (network K).fixed *ᵥ ![0, 0, 1, 0] = 0
    funext i
    simp [network, mulVec, dotProduct, Fin.sum_univ_four]
  · change (network K).incidence *ᵥ ![0, 0, 1, 0] = 0
    funext i
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl <;> simp [network, mulVec, dotProduct, Fin.sum_univ_four]
  · have bad := congrFun h 2
    simp at bad

variable [DecidableEq K]

/-- With the same finite input matrix, zero is soluble and a unit demand is impossible.
The two tests use the field reduction and the saved rows of Part 6. -/
theorem two_demands :
    ((fieldForm (network K).D).solve 0).isSome = true ∧
    (fieldForm (network K).D).solve 1 = none ∧
    ∃ ψ, Correction.Effective.dual (network K).D 1 = some ψ ∧
      ψ.comp (network K).D.mulVecLin = 0 ∧ ψ 1 ≠ 0 := by
  have bad : (fieldForm (network K).D).solve 1 = none := by
    apply ((fieldForm _).solve_none_iff _).mpr
    rintro ⟨x, hx⟩
    simp [network] at hx
  refine ⟨?_, bad, Correction.Effective.dual_of_failure _ _ bad⟩
  rw [Option.isSome_iff_ne_none, Ne, (fieldForm _).solve_none_iff]
  exact not_not.mpr ⟨0, Matrix.mulVec_zero _⟩

end Test

namespace System

variable {K : Type u} [Field K] {v f e d m : ℕ} (S : System K v f e d m)

/-- Unpack the fixed and allowed-effect tests of (21.1) on a numerical label. -/
theorem mem_labels (b : Fin v → K) :
    b ∈ S.labels ↔ S.fixed *ᵥ b = 0 ∧ ∃ h, S.incidence *ᵥ b = S.embed *ᵥ h := by
  change (_ ∧ ∃ h, S.embed *ᵥ h = S.incidence *ᵥ b) ↔ _
  exact and_congr Iff.rfl (exists_congr fun _ => eq_comm)

/-- Automorphisms in Proposition 21.2 are the labels whose entire effect vanishes. -/
theorem mem_stabilizer (b : Fin v → K) :
    b ∈ S.stabilizer ↔ S.fixed *ᵥ b = 0 ∧ S.incidence *ᵥ b = 0 := Iff.rfl

/-- Multiplying by the joint matrix computes the two original residuals of Theorem 23.2. -/
theorem joint_mulVec (b : Fin v → K) (h : Fin d → K) :
    S.joint *ᵥ Fin.append b h =
      Fin.append (S.fixed *ᵥ b) (S.incidence *ᵥ b - S.embed *ᵥ h) := by
  funext i
  cases i using Fin.addCases with
  | left i => simp [joint, mulVec, dotProduct, Fin.sum_univ_add]
  | right i =>
    simp [joint, mulVec, dotProduct, Fin.sum_univ_add, sub_eq_add_neg, Finset.sum_neg_distrib]

/-- Kernel membership checks exactly the fixed condition and the effect on every edge. -/
theorem joint_zero_iff (b : Fin v → K) (h : Fin d → K) :
    S.joint *ᵥ Fin.append b h = 0 ↔
      S.fixed *ᵥ b = 0 ∧ S.incidence *ᵥ b = S.embed *ᵥ h := by
  rw [joint_mulVec, ← sub_eq_zero (a := S.incidence *ᵥ b)]
  constructor
  · intro hz
    exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun hz (Fin.castAdd e i),
      funext fun j => by simpa only [Fin.append_right] using congrFun hz (Fin.natAdd f j)⟩
  · rintro ⟨hb, hh⟩
    rw [hb, hh]
    funext i
    cases i using Fin.addCases <;> simp

/-- Projecting the joint kernel onto vertices recovers every allowable label of (21.1). -/
theorem mem_labels_iff_joint (b : Fin v → K) :
    b ∈ S.labels ↔ ∃ h, S.joint *ᵥ Fin.append b h = 0 := by
  simp only [mem_labels, joint_zero_iff, exists_and_left]

end System

end SHIGURE.RepairMatrices
