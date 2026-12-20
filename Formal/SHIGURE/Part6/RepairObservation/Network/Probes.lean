import Formal.SHIGURE.Part6.RepairObservation.Network.Fixed

/-! # Primitive queries for Construction 21.1

## Implementation notes

Keep the state of each actual evaluation and subtract its known constant
part. A finite expression using addition and scalar multiplication specifies
the permitted combination. An arbitrary linear functional on the input
does not have to be available as a named parameter. A family of queries
is indexed by the permitted expressions chosen for it.
-/

namespace SHIGURE.Ariadne.Network
universe u p v w t r s
variable {V : Type w} [Quiver.{t} V]

/-- Expressions built from state evaluations, named parameter coordinates,
and finite linear combinations in Construction 21.1. -/
inductive Probe (R : Type u) (P : Type p) (A : Type v)
    [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
    (K : Cells.{w,t,r,s} V) where
  /-- Evaluate a primitive reference edge at a specified state. -/
  | edge (e : Edge V) (a : A) (ℓ : A →ₗ[R] R)
  /-- Evaluate the specified comparison at a state. -/
  | face (f : K.F) (a : A) (ℓ : A →ₗ[R] R)
  /-- Read a specified linear parameter coordinate. -/
  | parameter (ℓ : P →ₗ[R] R)
  /-- Add two readings. -/
  | add (q q' : Probe R P A K)
  /-- Apply a known scalar to a reading. -/
  | scale (r : R) (q : Probe R P A K)

namespace Primitives
variable {R : Type u} {P : Type p} {A : Type v}
  [CommRing R] [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  {K : Cells.{w,t,r,s} V} (D : Primitives R P A K)

/-- Evaluate the original operation and subtract the known value, without
using the computed input coefficients to obtain the reply. -/
def read (v : P) : Probe R P A K → R
  | .edge e a ℓ => ℓ (D.edge v e a - (D.M e a + D.t₀ e))
  | .face f a ℓ => ℓ (D.compare v f a - (D.c₀ f + a))
  | .parameter ℓ => ℓ v
  | .add q q' => read v q + read v q'
  | .scale r q => r * read v q

/-- Compile a specified query to a linear functional on the ambient
parameters, independently of its evaluation at any one input. -/
def functional : Probe R P A K → P →ₗ[R] R
  | .edge e _ ℓ => ℓ.comp ((LinearMap.proj e).comp D.T)
  | .face f _ ℓ => ℓ.comp ((LinearMap.proj f).comp D.C)
  | .parameter ℓ => ℓ
  | .add q q' => functional q + functional q'
  | .scale r q => r • functional q

/-- Construction 21.1. Reading a primitive edge at the origin gives
exactly its parameter coefficient after the constant is removed. -/
theorem edge_zero_read (v : P) (e : Edge V) (ℓ : A →ₗ[R] R) :
    ℓ (D.edge v e 0 - D.t₀ e) = ℓ (D.T v e) := by
  rw [D.edge_apply, map_zero, zero_add, add_sub_cancel_left]

/-- The value at any specified state works for both kinds of operations.
The assertion extends to all the allowed linear combinations. -/
theorem read_eq (v : P) (q : Probe R P A K) : D.read v q = D.functional q v := by
  induction q with
  | edge e a ℓ =>
    rw [read, D.edge_apply, add_sub_cancel_left]
    rfl
  | face f a ℓ =>
    rw [read, D.compare_apply, add_right_comm, add_sub_cancel_left]
    rfl
  | parameter ℓ => rfl
  | add q q' ih ih' => rw [read, ih, ih']; rfl
  | scale r q ih => rw [read, ih]; rfl

/-- The actual linear inquiry on the full input submodule of (21.1). -/
def query (U : Closed K) (q : Probe R P A K) : D.input U →ₗ[R] R :=
  (D.functional q).domRestrict (D.input U)

/-- Construction 21.1. No finite sample of the input or query set is
needed to verify the query responses on the whole admissible locus. -/
theorem read_query {J : Type*} (U : Closed K) (q : J → Probe R P A K)
    (v : D.input U) (j : J) :
    D.read v.val (q j) = D.query U (q j) v := D.read_eq v.val (q j)

end Primitives
end SHIGURE.Ariadne.Network
