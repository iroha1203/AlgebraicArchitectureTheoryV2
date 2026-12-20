import Formal.SHIGURE.Part6.RepairObservation.Regular.Translation

/-! # Named rows of the observation matrix in Setting 21.11

## Implementation notes

An observation keeps its name even when two expressions become equal at
a point. The computation starts with primitive evaluations at the chosen
states and subtracts their constants. The resulting row is compatible
with changes in the coefficient ring as well as with reindexing queries.
-/

noncomputable section
namespace SHIGURE.Ariadne.Regular.Data
open Matrix Network
universe w t r s
variable {V : Type w} [Quiver.{t} V] {K : Cells.{w,t,r,s} V}
  {R U I N A J J' : Type*} [CommRing R] [CommRing U]
  [Fintype A] [DecidableEq A] (D : Data R I N A J K)

/-- Keep the primitive family and list just the named queries in a set,
or more generally the expressions specified by any map of query names. -/
def pick (ι : J' → J) : Data R I N A J' K :=
  { D with probe := D.probe ∘ ι }

variable [Fintype N] [DecidableEq N]

/-- Observation coefficients generated from the expressions, with one row per name. -/
def observations : Matrix J N R :=
  LinearMap.toMatrix' (LinearMap.pi fun j => D.network.functional (D.probe j))

/-- A row evaluates the *original* operations at their specified states. -/
theorem observations_apply (v : N → R) (j : J) :
    (D.observations *ᵥ v) j = D.network.read v (D.probe j) := by
  rw [observations, LinearMap.toMatrix'_mulVec, D.network.read_eq]
  rfl

/-- Choosing queries exactly selects rows without affecting input coordinates. -/
theorem observations_pick (ι : J' → J) :
    (D.pick ι).observations = D.observations.submatrix ι id := rfl

variable (φ : R →+* U)

/-- Each specified evaluation with its constant removed commutes with
arbitrary scalar specialization, including the allowed linear combinations. -/
theorem map_functional (v : N → R) (q : Probe R (N → R) (A → R) K) :
    φ (D.network.functional q v) =
      (D.change φ).network.functional (castProbe φ q) (φ.toAddMonoidHom.compLeft N v) := by
  induction q with
  | edge e a ℓ =>
    change φ (ℓ (D.network.T v e)) =
      castRow φ ℓ ((D.change φ).network.T (φ.toAddMonoidHom.compLeft N v) e)
    rw [← D.map_T, Function.comp_apply, castRow_apply]
  | face f a ℓ =>
    change φ (ℓ (D.network.C v f)) =
      castRow φ ℓ ((D.change φ).network.C (φ.toAddMonoidHom.compLeft N v) f)
    rw [← D.map_C, Function.comp_apply, castRow_apply]
  | parameter ℓ => exact (castRow_apply φ ℓ v).symm
  | add q q' h h' =>
    rw [castProbe, Primitives.functional, Primitives.functional, LinearMap.add_apply,
      LinearMap.add_apply, map_add, h, h']
  | scale x q h =>
    rw [castProbe, Primitives.functional, Primitives.functional, LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, h]

/-- Even at a specialization where the queries coincide, the same matrix
with its original row names computes all observations. -/
theorem observations_map : (D.change φ).observations = D.observations.map φ :=
  matrix_map φ _ _ (fun v => funext fun j => D.map_functional φ v (D.probe j))

end SHIGURE.Ariadne.Regular.Data
