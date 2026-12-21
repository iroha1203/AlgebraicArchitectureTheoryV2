import Formal.SHIGURE.Part7.FiniteDetermination.RepairKernel
import Formal.SHIGURE.Part6.RepairObservation.Restore.Coordinates

/-! # Reading the finite matrices of (21.1) in Theorem 23.2

## Implementation notes

Specify finite coordinates for the ambient vertices, the prescribed
vertices, the full and permitted edge arrays and the relative face space.
The permission set enters through the edge submodule and its actual inclusion.
There is no chart supplied for the inverse image of that submodule on
vertices. The algorithm computes this chart and the full differential on it.

The construction is independent of the choice of coordinates on each of
the five input spaces. Sampling maps on the given unit vectors as in §21.2
also accommodates nonstandard bases without an extra change-of-basis assumption.
-/

namespace SHIGURE.RepairMatrices

open Matrix Correction

variable {K V W X Y : Type*} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
  {v f e d m : ℕ} (U : Submodule K X) (p : V →ₗ[K] W) (δ : V →ₗ[K] X)
  (D : U →ₗ[K] Y) (a : V ≃ₗ[K] (Fin v → K)) (c : W ≃ₗ[K] (Fin f → K))
  (z : X ≃ₗ[K] (Fin e → K)) (b : U ≃ₗ[K] (Fin d → K)) (y : Y ≃ₗ[K] (Fin m → K))

/-- Finite matrices for (21.1). The ambient inclusion encodes both fixed and forbidden edges. -/
def encode : System K v f e d m where
  fixed := coordinateMatrix a c p
  incidence := coordinateMatrix a z δ
  embed := coordinateMatrix b z U.subtype
  D := coordinateMatrix b y D

/-- The two tests defining the permissible vertex cochains of (21.1). -/
def permitted : Submodule K V := LinearMap.ker p ⊓ U.comap δ

/-- The edge effect of an allowable vertex cochain, with its permitted support retained. -/
def shift : permitted U p δ →ₗ[K] U :=
  (δ.domRestrict (permitted U p δ)).codRestrict U fun t => t.property.2

local notation "M" => encode U p δ D a c z b y

/-- Injectivity required for projecting the joint basis is automatic for the original inclusion. -/
theorem encode_injective : Function.Injective (fun h => (M).embed *ᵥ h) := by
  intro h h' eq
  change coordinateMatrix b z U.subtype *ᵥ h = coordinateMatrix b z U.subtype *ᵥ h' at eq
  rw [coordinateMatrix_mulVec, coordinateMatrix_mulVec] at eq
  exact b.symm.injective (Subtype.ext (z.injective eq))

/-- The correction equation on the computed rows is the original equation for every input. -/
theorem encode_equation (r : Y) (h : Fin d → K) :
    (M).D *ᵥ h = y r ↔ D (b.symm h) = r :=
  coordinateMatrix_eq_iff b y D h r

/-- The two finite tests on a vertex and edge vector are precisely the original tests. -/
theorem encode_conditions (w : Fin v → K) (h : Fin d → K) :
    ((M).fixed *ᵥ w = 0 ∧ (M).incidence *ᵥ w = (M).embed *ᵥ h) ↔
      p (a.symm w) = 0 ∧ δ (a.symm w) = (b.symm h).val := by
  change (coordinateMatrix a c p *ᵥ w = 0 ∧
    coordinateMatrix a z δ *ᵥ w = coordinateMatrix b z U.subtype *ᵥ h) ↔ _
  rw [coordinateMatrix_mulVec, coordinateMatrix_mulVec, coordinateMatrix_mulVec,
    map_eq_zero_iff _ c.injective, z.injective.eq_iff]
  exact Iff.rfl

variable [DecidableEq K]

/-- A computed label belongs to the exact original vertex space, and the effect block gives
its original differential in the ambient edge array. -/
theorem decode_pair (t : Fin (M).labelCount → K) :
    a.symm ((M).vertexBasis *ᵥ t) ∈ permitted U p δ ∧
    δ (a.symm ((M).vertexBasis *ᵥ t)) = (b.symm ((M).action *ᵥ t)).val := by
  obtain ⟨hf, he⟩ := (encode_conditions U p δ D a c z b y _ _).mp ((M).pair_spec t)
  refine ⟨⟨hf, ?_⟩, he⟩
  change δ _ ∈ U
  rw [he]
  exact Subtype.property _

omit [DecidableEq K] in
/-- Every original vertex label supplies a valid joint vector without choosing a basis
of the permissible vertex cochains in advance. -/
theorem encode_pair (w : permitted U p δ) :
    (M).fixed *ᵥ a w.val = 0 ∧
    (M).incidence *ᵥ a w.val = (M).embed *ᵥ b (shift U p δ w) := by
  rw [encode_conditions, a.symm_apply_apply, b.symm_apply_apply]
  exact ⟨w.property.1, rfl⟩

/-- Theorem 23.2. The computed vertex parameters and original permissible cochains
are linearly isomorphic, with inverse using the computed free rows of the joint system. -/
def labelCoordinates : (Fin (M).labelCount → K) ≃ₗ[K] permitted U p δ where
  toLinearMap := (a.symm.toLinearMap.comp (M).vertexBasis.mulVecLin).codRestrict _
    (fun t => (decode_pair U p δ D a c z b y t).1)
  invFun w := (M).readPair (a w.val) (b (shift U p δ w))
  left_inv t := by
    let w : permitted U p δ :=
      ⟨a.symm ((M).vertexBasis *ᵥ t), (decode_pair U p δ D a c z b y t).1⟩
    have he : shift U p δ w = b.symm ((M).action *ᵥ t) :=
      Subtype.ext (decode_pair U p δ D a c z b y t).2
    change (M).readPair (a (a.symm ((M).vertexBasis *ᵥ t))) (b (shift U p δ w)) = t
    rw [he, b.apply_symm_apply, a.apply_symm_apply, System.readPair_apply]
  right_inv w := by
    obtain ⟨hf, he⟩ := encode_pair U p δ D a c z b y w
    apply Subtype.ext
    change a.symm ((M).vertexBasis *ᵥ (M).readPair (a w.val) (b (shift U p δ w))) = w.val
    rw [((M).pair_readPair hf he).1, a.symm_apply_apply]

/-- The original label has exactly the vertex coordinates read off the computed columns. -/
theorem labelCoordinates_val (t : Fin (M).labelCount → K) :
    (labelCoordinates U p δ D a c z b y t).val = a.symm ((M).vertexBasis *ᵥ t) := rfl

/-- The effect computed by elimination agrees with the original degree-zero differential. -/
theorem labelCoordinates_effect (t : Fin (M).labelCount → K) :
    b.symm ((M).action *ᵥ t) = shift U p δ (labelCoordinates U p δ D a c z b y t) :=
  Subtype.ext (decode_pair U p δ D a c z b y t).2.symm

/-- The native chain identity implies the corresponding matrix identity for every label. -/
theorem action_chain (hd : ∀ w, D (shift U p δ w) = 0) (t : Fin (M).labelCount → K) :
    (M).D *ᵥ ((M).action *ᵥ t) = 0 := by
  rw [← map_zero y, encode_equation, labelCoordinates_effect, hd]

/-- For a map tested in finite coordinates, the computed null columns decode to a basis of
the original kernel. This uses the given equivalence on the source, without choosing a
basis of the kernel as input. -/
theorem kernel_basis_on_chart (A : Smith.Mat K f v) (g : (Fin v → K) ≃ₗ[K] V)
    (hp : ∀ w, A *ᵥ w = 0 ↔ p (g w) = 0) :
    ∃ B : Module.Basis (Fin (nullity A)) K (LinearMap.ker p),
      ∀ i, (B i).val = g ((directions A).col i) := by
  let F : (Fin (nullity A) → K) →ₗ[K] LinearMap.ker p :=
    (g.toLinearMap.comp (directions A).mulVecLin).codRestrict _
      fun t => (hp _).mp (directions_zero A t)
  have hF : Function.Bijective F := by
    constructor
    · intro t t' h
      exact (Smith.fieldForm A).kernelMatrix_injective (g.injective (congrArg Subtype.val h))
    · intro x
      have hx : A *ᵥ g.symm x.val = 0 := by
        rw [hp, g.apply_symm_apply]
        exact x.property
      obtain ⟨t, ht, _⟩ := (kernel_iff_existsUnique A _).mp hx
      exact ⟨t, Subtype.ext ((congrArg g ht).trans (g.apply_symm_apply x.val))⟩
  refine ⟨Module.Basis.ofEquivFun (LinearEquiv.ofBijective F hF).symm, fun i => ?_⟩
  rw [Module.Basis.coe_ofEquivFun]
  change g (directions A *ᵥ Pi.single i 1) = _
  rw [Matrix.mulVec_single_one]

local notation "Λ" => labelCoordinates U p δ D a c z b y

/-- All three basis matrices of Theorem 23.2 in the original spaces of (21.1).
The action on each vertex basis vector is the corresponding column of the effect block. -/
theorem original_bases :
    (∃ B : Module.Basis (Fin (nullity (M).D)) K (LinearMap.ker D),
      ∀ i, b (B i).val = (directions (M).D).col i) ∧
    (∃ B : Module.Basis (Fin (M).labelCount) K (permitted U p δ),
      ∀ i, a (B i).val = (M).vertexBasis.col i ∧
        b (shift U p δ (B i)) = (M).action.col i) ∧
    (∃ B : Module.Basis (Fin (nullity (M).action)) K (LinearMap.ker (shift U p δ)),
      ∀ i, a (B i).val.val = (M).stabilizerBasis.col i) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨B, hB⟩ := kernel_basis_on_chart D (M).D b.symm (fun w => by
      rw [← map_zero y, encode_equation])
    exact ⟨B, fun i => by rw [hB, b.apply_symm_apply]⟩
  · refine ⟨Module.Basis.ofEquivFun (Λ).symm, fun i => ?_⟩
    rw [Module.Basis.coe_ofEquivFun]
    change a ((Λ) (Pi.single i 1)).val = _ ∧ b (shift U p δ ((Λ) (Pi.single i 1))) = _
    rw [labelCoordinates_val, a.apply_symm_apply, ← labelCoordinates_effect,
      b.apply_symm_apply, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
    exact ⟨rfl, rfl⟩
  · obtain ⟨B, hB⟩ := kernel_basis_on_chart (shift U p δ) (M).action (Λ) (fun t => by
      rw [← labelCoordinates_effect, map_eq_zero_iff _ b.symm.injective])
    refine ⟨B, fun i => ?_⟩
    rw [hB, labelCoordinates_val, a.apply_symm_apply, ← Matrix.mulVec_single_one,
      ← Matrix.mulVec_single_one, System.stabilizerBasis_mulVec]

end SHIGURE.RepairMatrices
