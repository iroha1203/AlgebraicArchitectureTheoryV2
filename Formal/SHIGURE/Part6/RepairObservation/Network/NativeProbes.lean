import Formal.SHIGURE.Part6.RepairObservation.Network.Generation
import Formal.SHIGURE.Part6.RepairObservation.Network.Probes

/-! # Actual queries in the affine tower of Construction 21.1

## Implementation notes

Read the selected operations and the actual comparisons before removing
the known constants. Even outside the input kernel these evaluations
agree with the primitive expression, so restricting the domain suffices
for every allowed linear query on the validated family.
-/

noncomputable section
namespace SHIGURE.Ariadne.Network.Primitives
open Quiver AffineTower
universe u p v w t r s
variable {k : Type u} [Field k] {P : Type p} [AddCommGroup P] [Module k P]
  {A : Type v} [AddCommGroup A] [Module k A]
  {V : Type w} [Quiver.{t} V] {x y : V} {K : Cells.{w,t,r,s} V}
  (D : Primitives k P A K)
  (L : Edge V → A ≃ᵃ[k] A) (U : Closed K)
  (align : ∀ f, linearPart D.M (K.left f) = linearPart D.M (K.right f))

/-- The reference operation in the original tower is the edge of (21.2). -/
theorem actual_edge (v : P) (e : Edge V) (a : A) :
    (show A ≃ᵃ[k] A from (selection L (D.ref v)).base e) a = D.edge v e a := by
  rw [AffineTower.base, D.ref_apply]

/-- Reading the actual comparison on every state returns its given shift. -/
theorem actual_compare (v : P) (f : K.F) (a : A) :
    (show A ≃ᵃ[k] A from arrow ((D.actual L align v).compare f)) a = D.compare v f a := rfl

/-- Implement a query directly on the selected edges and comparison arrows. -/
def nativeRead (v : P) : Probe k P A K → k
  | .edge e a ℓ =>
    ℓ ((show A ≃ᵃ[k] A from (selection L (D.ref v)).base e) a - (D.M e a + D.t₀ e))
  | .face f a ℓ =>
    ℓ ((show A ≃ᵃ[k] A from arrow ((D.actual L align v).compare f)) a - (D.c₀ f + a))
  | .parameter ℓ => ℓ v
  | .add q q' => nativeRead v q + nativeRead v q'
  | .scale r q => r * nativeRead v q

/-- The actual readings coincide with the evaluation of (21.2). -/
theorem nativeRead_eq (v : P) (q : Probe k P A K) :
    D.nativeRead L align v q = D.read v q := by
  induction q with
  | edge e a ℓ => rw [nativeRead, D.actual_edge, read]
  | face f a ℓ => rw [nativeRead, D.actual_compare, read]
  | parameter ℓ => rfl
  | add q q' ih ih' => rw [nativeRead, read, ih, ih']
  | scale r q ih => rw [nativeRead, read, ih]

/-- Actual and linear queries agree for all admissible inputs, for
any family of allowed expressions. -/
theorem native_query {J : Type*} (q : J → Probe k P A K) (v : D.input U) (j : J) :
    D.nativeRead L align v.val (q j) = D.query U (q j) v :=
  (D.nativeRead_eq L align v.val (q j)).trans (D.read_query U q v j)

end SHIGURE.Ariadne.Network.Primitives
