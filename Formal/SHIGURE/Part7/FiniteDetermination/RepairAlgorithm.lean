import Formal.SHIGURE.Part7.FiniteDetermination.RepairKernel
import Formal.SHIGURE.Part7.FiniteDetermination.RepairAction
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Field
import Mathlib.Algebra.Group.Equiv.TypeTags

/-! # The finite matrix algorithm of Theorem 23.2

## Implementation notes

The numerical output stores dimensions and actual matrices. It uses no
enumeration of the field or of the coefficients on the solution fiber.
The output has a separate label matrix and effect matrix to retain the full
groupoid of Proposition 21.2. Reading the free coordinates also allows one
to compute the induced action on the affine parameters by matrix multiplication.

The three reductions are on the correction equation, the joint vertex and
edge conditions, and the effect block of the joint kernel. The last two are
needed only for a successful demand. The pivot bounds are consequences of
the size-decreasing recursion of §19. A zero test is sufficient for each
scalar decision throughout these reductions and the subsequent row scan.
-/

namespace SHIGURE.RepairMatrices

open Matrix Smith CategoryTheory Ariadne.EquationAction
universe u

/-- The successful output of Theorem 23.2, with dimensions retained for direct evaluation.
No enumeration of the parameter spaces is required, even over infinite fields. -/
structure Tables (K : Type u) (v d : ℕ) where
  /-- A particular correction. -/
  origin : Fin d → K
  /-- Number of unrestricted parameters in the affine correction space. -/
  free : ℕ
  /-- Number of unrestricted vertex parameters. -/
  labels : ℕ
  /-- Number of unrestricted parameters for a stabilizer. -/
  autos : ℕ
  /-- Correction kernel basis. -/
  columns : Mat K d free
  /-- Read free coordinates from a difference of corrections. -/
  read : Mat K free d
  /-- Basis of permitted vertex vectors in original vertex coordinates. -/
  vertices : Mat K v labels
  /-- Action of a vertex parameter in correction coordinates. -/
  effect : Mat K d labels
  /-- Stabilizer basis in the original vertex coordinates. -/
  stabilizers : Mat K v autos
  /-- Stabilizer basis in the computed vertex parameters. -/
  autoParameters : Mat K labels autos

variable {K : Type u} [Field K] {v f e d m : ℕ} (S : System K v f e d m)
namespace System

section
variable [DecidableEq K]

/-- Assemble the matrices computed on the soluble branch of Theorem 23.2. -/
def table (x₀ : Fin d → K) : Tables K v d where
  origin := x₀
  free := nullity S.D
  labels := S.labelCount
  autos := nullity S.action
  columns := directions S.D
  read := readFree S.D
  vertices := S.vertexBasis
  effect := S.action
  stabilizers := S.stabilizerBasis
  autoParameters := directions S.action

/-- The complete output algorithm for any finite matrices and demand in Theorem 23.2. -/
def run (r : Fin m → K) : Tables K v d ⊕ (Fin m → K) :=
  (eliminate S.D r).map S.table id

/-- Every successful table is precisely the computed one, with its reported origin a solution. -/
theorem run_left {r : Fin m → K} {T : Tables K v d} (h : S.run r = .inl T) :
    T = S.table T.origin ∧ S.D *ᵥ T.origin = r := by
  unfold run at h
  cases he : eliminate S.D r with
  | inl x =>
    rw [he] at h
    cases h
    exact ⟨rfl, (eliminate_left S.D he).1⟩
  | inr ψ => rw [he] at h; contradiction

/-- The row returned by the algorithm is the exact row found by elimination. -/
theorem run_right (r ψ : Fin m → K) :
    S.run r = .inr ψ ↔ eliminate S.D r = .inr ψ := by
  unfold run
  cases eliminate S.D r <;> simp

/-- The returned columns and saved rows can be used directly, without another elimination.
They give mutually inverse formulas on the whole affine fiber over any effective field. -/
theorem run_coordinates {r : Fin m → K} {T : Tables K v d} (h : S.run r = .inl T) :
    (∀ t, S.D *ᵥ (T.origin + T.columns *ᵥ t) = r ∧
      T.read *ᵥ ((T.origin + T.columns *ᵥ t) - T.origin) = t) ∧
    (∀ x, S.D *ᵥ x = r ↔ T.origin + T.columns *ᵥ (T.read *ᵥ (x - T.origin)) = x) := by
  obtain ⟨ht, h₀⟩ := S.run_left h
  rw [ht]
  refine ⟨fun t => ⟨substitute_solves S.D h₀ t, recover_substitute S.D T.origin t⟩, ?_⟩
  intro x
  change S.D *ᵥ x = r ↔ substitute S.D T.origin (recover S.D T.origin x) = x
  exact ⟨fun hx => substitute_recover S.D h₀ hx,
    fun hx => (congrArg (S.D *ᵥ ·) hx.symm).trans (substitute_solves S.D h₀ _)⟩

/-- The vertex columns in any successful output are exactly the solutions of the two
fixed and forbidden tests, and the reported effect agrees in the ambient edge space. -/
theorem run_labels {r : Fin m → K} {T : Tables K v d} (h : S.run r = .inl T) :
    (∀ w, w ∈ S.labels ↔ ∃ t, T.vertices *ᵥ t = w) ∧
    (∀ t, S.incidence *ᵥ (T.vertices *ᵥ t) = S.embed *ᵥ (T.effect *ᵥ t)) ∧
    (∀ w, w ∈ S.stabilizer ↔ ∃ t, T.stabilizers *ᵥ t = w) ∧
    (∀ t, T.vertices *ᵥ (T.autoParameters *ᵥ t) = T.stabilizers *ᵥ t) := by
  rw [(S.run_left h).1]
  exact ⟨S.mem_labels_iff, fun t => (S.pair_spec t).2, S.mem_stabilizer_iff,
    fun t => mulVec_mulVec t S.vertexBasis (directions S.action)⟩

/-- Termination bounds for the three reductions of Theorem 23.2. Each successful pivot in
the field strategy removes one remaining row and one remaining column. -/
theorem pivot_bounds :
    (fieldForm S.D).diag.rank ≤ min m d ∧
    (fieldForm S.joint).diag.rank ≤ min (f + e) (v + d) ∧
    (fieldForm S.action).diag.rank ≤ min d S.labelCount :=
  ⟨pivot_bound _, pivot_bound _, pivot_bound _⟩

/-- The two possible outcomes are exhaustive. Each reported matrix comes from the computed
table, and every failure returns a row of the saved transformation. -/
theorem run_spec (r : Fin m → K) :
    (∃ x₀, S.run r = .inl (S.table x₀) ∧ S.D *ᵥ x₀ = r) ∨
    (∃ ψ, S.run r = .inr ψ ∧ ψ ᵥ* S.D = 0 ∧ ψ ⬝ᵥ r ≠ 0 ∧
      ∃ i : Fin (m - (fieldForm S.D).diag.rank),
        ψ = (fieldForm S.D).change.left.val (trailing (fieldForm S.D).diag.rows i)) := by
  unfold run
  cases h : eliminate S.D r with
  | inl x₀ => exact .inl ⟨x₀, rfl, (eliminate_left S.D h).1⟩
  | inr ψ => exact .inr ⟨ψ, rfl, eliminate_right S.D h⟩

/-- A successful output exists precisely for a soluble equation (21.1). -/
theorem run_success (r : Fin m → K) :
    (∃ x, S.D *ᵥ x = r) ↔ ∃ x₀, S.run r = .inl (S.table x₀) ∧ S.D *ᵥ x₀ = r := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := (soluble_iff S.D r).mp h
    exact ⟨x, by rw [run, hx]; rfl, he⟩
  · rintro ⟨x, _, h⟩
    exact ⟨x, h⟩

/-- If the system is inconsistent, the algorithm produces a verifiable separating row. -/
theorem run_failure (r : Fin m → K) :
    (¬ ∃ x, S.D *ᵥ x = r) ↔ ∃ ψ, S.run r = .inr ψ ∧ ψ ᵥ* S.D = 0 ∧ ψ ⬝ᵥ r ≠ 0 := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hz, hn⟩ := (infeasible_iff S.D r).mp h
    exact ⟨ψ, by rw [run, hψ]; rfl, hz, hn⟩
  · rintro ⟨_, _, hz, hn⟩
    exact no_solution_of_row _ hz hn

/-- The three matrices in a successful output are bases for the required spaces.
Injectivity here is furnished by the edge inclusion in Construction 21.1. -/
theorem table_bases (x₀ : Fin d → K) (hi : Function.Injective (fun h => S.embed *ᵥ h)) :
    (∃ b : Module.Basis (Fin (S.table x₀).free) K (LinearMap.ker S.D.mulVecLin),
      ∀ i j, (b j).val i = (S.table x₀).columns i j) ∧
    (∃ b : Module.Basis (Fin (S.table x₀).labels) K S.labels,
      ∀ i j, (b j).val i = (S.table x₀).vertices i j) ∧
    (∃ b : Module.Basis (Fin (S.table x₀).autos) K S.stabilizer,
      ∀ i j, (b j).val i = (S.table x₀).stabilizers i j) :=
  ⟨directions_basis S.D, S.vertex_basis hi, S.stabilizer_basis hi⟩

end

/-- The effective-field interface of Theorem 23.2 uses just the given scalar zero test. -/
def runWithZeroTest (zero : ∀ x : K, Decidable (x = 0)) (r : Fin m → K) :
    Tables K v d ⊕ (Fin m → K) :=
  letI := LocalVisibility.Affine.eqOfZeroTest zero
  S.run r

/-- The zero-test algorithm has the same output, independently of the scalar decision proof. -/
theorem runWithZeroTest_eq [de : DecidableEq K] (zero : ∀ x : K, Decidable (x = 0))
    (r : Fin m → K) : S.runWithZeroTest zero r = S.run r := by
  unfold runWithZeroTest
  rw [Subsingleton.elim (LocalVisibility.Affine.eqOfZeroTest zero) de]

end System

variable [DecidableEq K]

/-- The computed parameters of the kernel of any of our three reductions are linear
coordinates with an inverse given by the saved rows of the inverse column change. -/
def kernelCoordinates (A : Mat K m d) :
    (Fin (nullity A) → K) ≃ₗ[K] LinearMap.ker A.mulVecLin where
  toLinearMap := (directions A).mulVecLin.codRestrict _ (directions_zero A)
  invFun x := readFree A *ᵥ x.val
  left_inv t := readFree_directions A t
  right_inv x := Subtype.ext ((directions_readFree_iff A x.val).mpr x.property)

namespace System

variable (hd : ∀ t, S.D *ᵥ (S.action *ᵥ t) = 0)

/-- The full action computed on the equation fiber of Theorem 23.2. The chain identity is
obtained from the original degree-zero differential of Construction 21.1. -/
abbrev Action (r : Fin m → K) := Fiber S.D.mulVecLin S.action.mulVecLin hd r

variable {r : Fin m → K} {x₀ : Fin d → K}

/-- The free variables output in Theorem 23.2 give all objects of the computed action. -/
def objectCoordinates (h₀ : S.D *ᵥ x₀ = r) :
    (Fin (nullity S.D) → K) ≃ S.Action hd r :=
  (solutionCoordinates S.D h₀).trans (points S.D.mulVecLin S.action.mulVecLin hd r)

/-- Evaluating a computed object gives precisely the affine family in the output table. -/
theorem objectCoordinates_value (h₀ : S.D *ᵥ x₀ = r) (t : Fin (nullity S.D) → K) :
    value (S.objectCoordinates hd h₀ t) = (S.table x₀).origin + (S.table x₀).columns *ᵥ t := rfl

/-- The inverse reads the saved free coordinates on the difference with the origin. -/
theorem objectCoordinates_symm (h₀ : S.D *ᵥ x₀ = r) (x : S.Action hd r) :
    (S.objectCoordinates hd h₀).symm x =
      (S.table x₀).read *ᵥ (value x - (S.table x₀).origin) := rfl

/-- Reidentifying a correction acts on its parameters by this computed matrix. -/
def parameterAction : Mat K (nullity S.D) S.labelCount :=
  readFree S.D * S.action

include hd in
/-- The action with matrix `parameterAction` recovers the full translation on corrections. -/
theorem parameterAction_spec (x₀ : Fin d → K) (t : Fin (nullity S.D) → K)
    (b : Fin S.labelCount → K) :
    substitute S.D x₀ (t + S.parameterAction *ᵥ b) =
      substitute S.D x₀ t + S.action *ᵥ b := by
  rw [substitute_add, parameterAction, ← mulVec_mulVec,
    (directions_readFree_iff S.D _).mpr (hd b)]

/-- Every reidentification between these two objects comes from a unique full label
with the indicated effect. This includes parallel arrows. -/
def arrowCoordinates (x y : S.Action hd r) :
    {t : Fin S.labelCount → K // value y = value x + S.action *ᵥ t} ≃ (x ⟶ y) where
  toFun t := move x y t.val t.property
  invFun g := ⟨label g, target g⟩
  left_inv _ := rfl
  right_inv _ := hom_ext rfl

/-- The computed identity has the zero vertex parameter. -/
theorem identity_label (x : S.Action hd r) :
    ((S.arrowCoordinates hd x x).symm (𝟙 x)).val = 0 := label_id x

/-- All compositions in Proposition 21.2 are computed by adding the chosen parameters. -/
theorem composition_label {x y z : S.Action hd r} (g : x ⟶ y) (h : y ⟶ z) :
    ((S.arrowCoordinates hd x z).symm (g ≫ h)).val =
      ((S.arrowCoordinates hd x y).symm g).val + ((S.arrowCoordinates hd y z).symm h).val :=
  label_comp g h

/-- The additive free parameters of the action kernel classify the full automorphism
group at each object, respecting its multiplication. -/
def autCoordinates (x : S.Action hd r) :
    Multiplicative (Fin (nullity S.action) → K) ≃* Aut x :=
  (AddEquiv.toMultiplicative (kernelCoordinates S.action).toAddEquiv).trans (stabilizerEquiv x)

/-- The stabilizer matrix of the output table decodes automorphisms into vertex vectors. -/
theorem autCoordinates_vertex (x : S.Action hd r) (t : Fin (nullity S.action) → K) :
    S.vertexBasis *ᵥ label (S.autCoordinates hd x (.ofAdd t)).hom =
      S.stabilizerBasis *ᵥ t :=
  mulVec_mulVec t S.vertexBasis (directions S.action)

end System

end SHIGURE.RepairMatrices
