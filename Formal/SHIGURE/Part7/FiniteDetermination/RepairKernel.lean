import Formal.SHIGURE.Part7.FiniteDetermination.RepairMatrices
import Formal.SHIGURE.Part7.FiniteDetermination.RepairElimination

/-! # Computed reidentifications and stabilizers (Theorem 23.2)

## Implementation notes

Eliminate the joint system once. The upper block of its kernel matrix
contains the original vertex labels. The lower block contains their
effects in the allowed correction space. Projection onto the upper
block is injective because the effect is included into the whole edge
space by a monomorphism. Eliminating the lower block finds the kernel
of this action and retains automorphisms with zero effect.

All matrices and inverse coordinate formulas are computed from the input.
Injectivity enters only in the proof that the first projection is faithful.
The inclusion in Construction 21.1 supplies that proof.
-/

namespace SHIGURE.RepairMatrices.System

open Matrix Smith
universe u
variable {K : Type u} [Field K] [DecidableEq K] {v f e d m : ℕ} (S : System K v f e d m)

/-- Free coordinates for the reidentifications of (21.1). -/
abbrev labelCount := nullity S.joint

/-- The vertex-vector part of the computed kernel matrix in Theorem 23.2. -/
def vertexBasis : Mat K v S.labelCount :=
  Matrix.of fun i => directions S.joint (Fin.castAdd d i)

/-- The simultaneous effect of every basis vector on the correction coordinates. -/
def action : Mat K d S.labelCount :=
  Matrix.of fun i => directions S.joint (Fin.natAdd v i)

/-- Read the joint parameter from a vertex vector and a specified correction effect. -/
def readPair (b : Fin v → K) (h : Fin d → K) : Fin S.labelCount → K :=
  readFree S.joint *ᵥ Fin.append b h

/-- The stabilizer basis in the original vertex coordinates, obtained by eliminating the
computed action and substituting its homogeneous parameters. -/
def stabilizerBasis : Mat K v (nullity S.action) :=
  S.vertexBasis * directions S.action

/-- Evaluate the vertex stabilizer by first taking its coordinates in the kernel of the action. -/
theorem stabilizerBasis_mulVec (t : Fin (nullity S.action) → K) :
    S.stabilizerBasis *ᵥ t = S.vertexBasis *ᵥ (directions S.action *ᵥ t) :=
  (mulVec_mulVec t S.vertexBasis (directions S.action)).symm

/-- The two blocks give back exactly the joint kernel element. -/
theorem append_pair (t : Fin S.labelCount → K) :
    Fin.append (S.vertexBasis *ᵥ t) (S.action *ᵥ t) = directions S.joint *ᵥ t :=
  Fin.append_castAdd_natAdd (m := v) (n := d) (f := directions S.joint *ᵥ t)

/-- Each computed label fixes the prescribed vertices and has the reported effect on every edge. -/
theorem pair_spec (t : Fin S.labelCount → K) :
    S.fixed *ᵥ (S.vertexBasis *ᵥ t) = 0 ∧
    S.incidence *ᵥ (S.vertexBasis *ᵥ t) = S.embed *ᵥ (S.action *ᵥ t) := by
  rw [← joint_zero_iff, append_pair]
  exact directions_zero _ _

/-- Reading the two blocks preserves each independent translation parameter.
Simplification cancels the simultaneous readout of the two blocks. -/
@[simp] theorem readPair_apply (t : Fin S.labelCount → K) :
    S.readPair (S.vertexBasis *ᵥ t) (S.action *ᵥ t) = t := by
  rw [readPair, append_pair, readFree_directions]

/-- Every allowable pair is recovered with its original vertex and edge values. -/
theorem pair_readPair {b : Fin v → K} {h : Fin d → K}
    (hf : S.fixed *ᵥ b = 0) (hd : S.incidence *ᵥ b = S.embed *ᵥ h) :
    S.vertexBasis *ᵥ S.readPair b h = b ∧ S.action *ᵥ S.readPair b h = h := by
  have he : Fin.append (S.vertexBasis *ᵥ S.readPair b h) (S.action *ᵥ S.readPair b h) =
      Fin.append b h := by
    rw [append_pair, readPair, directions_readFree_iff, joint_zero_iff]
    exact ⟨hf, hd⟩
  exact ⟨funext fun i => by simpa only [Fin.append_left] using congrFun he (Fin.castAdd d i),
    funext fun j => by simpa only [Fin.append_right] using congrFun he (Fin.natAdd v j)⟩

/-- The computed vertex columns span the exact inverse image required by (21.1). -/
theorem mem_labels_iff (b : Fin v → K) :
    b ∈ S.labels ↔ ∃ t, S.vertexBasis *ᵥ t = b := by
  rw [mem_labels]
  constructor
  · rintro ⟨hf, h, hd⟩
    exact ⟨_, (S.pair_readPair hf hd).1⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(S.pair_spec t).1, _, (S.pair_spec t).2⟩

/-- A kernel vector of the action projects to a vertex vector with zero edge effect. -/
theorem mem_stabilizer_iff (b : Fin v → K) :
    b ∈ S.stabilizer ↔ ∃ t, S.stabilizerBasis *ᵥ t = b := by
  rw [mem_stabilizer]
  constructor
  · rintro ⟨hf, hd⟩
    obtain ⟨hb, he⟩ := S.pair_readPair hf (hd.trans (Matrix.mulVec_zero S.embed).symm)
    obtain ⟨t, ht, _⟩ := (kernel_iff_existsUnique S.action _).mp he
    exact ⟨t, by rw [stabilizerBasis, ← mulVec_mulVec, ht, hb]⟩
  · rintro ⟨t, rfl⟩
    rw [stabilizerBasis, ← mulVec_mulVec]
    obtain ⟨hf, hd⟩ := S.pair_spec (directions S.action *ᵥ t)
    rw [directions_zero, Matrix.mulVec_zero] at hd
    exact ⟨hf, hd⟩

variable (hi : Function.Injective (fun h => S.embed *ᵥ h))

include hi in
/-- The actual edge inclusion of (21.1) makes projection to vertex labels injective. -/
theorem vertexBasis_injective : Function.Injective (fun t => S.vertexBasis *ᵥ t) := by
  intro t t' he
  change S.vertexBasis *ᵥ t = S.vertexBasis *ᵥ t' at he
  have eq := (S.pair_spec t).2.symm.trans
    ((congrArg (fun b => S.incidence *ᵥ b) he).trans (S.pair_spec t').2)
  have ht := S.readPair_apply t
  rw [he, hi eq, readPair_apply] at ht
  exact ht.symm

include hi in
/-- Theorem 23.2. The computed columns form a basis of the full permitted vertex space. -/
theorem vertex_basis :
    ∃ b : Module.Basis (Fin S.labelCount) K S.labels,
      ∀ i j, (b j).val i = S.vertexBasis i j :=
  Smith.basis_of_columns _ _ (S.vertexBasis_injective hi) S.mem_labels_iff

include hi in
/-- Theorem 23.2. The stabilizer is represented by a basis in original vertex coordinates. -/
theorem stabilizer_basis :
    ∃ b : Module.Basis (Fin (nullity S.action)) K S.stabilizer,
      ∀ i j, (b j).val i = S.stabilizerBasis i j := by
  refine Smith.basis_of_columns _ _ ?_ S.mem_stabilizer_iff
  intro t t' h
  change S.stabilizerBasis *ᵥ t = S.stabilizerBasis *ᵥ t' at h
  rw [stabilizerBasis, ← mulVec_mulVec, ← mulVec_mulVec] at h
  exact (fieldForm S.action).kernelMatrix_injective (S.vertexBasis_injective hi h)

/-- Read vertex coordinates without requiring the effect to be supplied by the caller. -/
def readVertex (b : Fin v → K) : Fin S.labelCount → K :=
  (fieldForm S.vertexBasis).solution b 0

/-- On any allowable vertex vector the numerical inverse succeeds. -/
theorem vertex_readVertex (b : S.labels) : S.vertexBasis *ᵥ S.readVertex b.val = b.val :=
  (fieldForm S.vertexBasis).solution_spec _
    (((fieldForm S.vertexBasis).exists_iff _).mp ((S.mem_labels_iff _).mp b.property)) 0

/-- The actual linear coordinate isomorphism of Theorem 23.2, with both maps executable. -/
def vertexCoordinates : (Fin S.labelCount → K) ≃ₗ[K] S.labels where
  toLinearMap := S.vertexBasis.mulVecLin.codRestrict _ fun t => (S.mem_labels_iff _).mpr ⟨t, rfl⟩
  invFun b := S.readVertex b.val
  left_inv t := S.vertexBasis_injective hi
    (S.vertex_readVertex ⟨_, (S.mem_labels_iff _).mpr ⟨t, rfl⟩⟩)
  right_inv b := Subtype.ext (S.vertex_readVertex b)

/-- Decoding a parameter applies the vertex block of the same elimination. -/
theorem vertexCoordinates_val (t : Fin S.labelCount → K) :
    (S.vertexCoordinates hi t).val = S.vertexBasis *ᵥ t := rfl

end SHIGURE.RepairMatrices.System
