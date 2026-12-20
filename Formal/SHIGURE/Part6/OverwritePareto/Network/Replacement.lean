import Formal.SHIGURE.Part6.RepairObservation.Network.Primitive
import Mathlib.Data.Finset.Powerset
import Mathlib.LinearAlgebra.Pi

/-! # Concrete overwrites of the primitive affine network in (21.18)

## Implementation notes

The written values have one entry per edge of the chosen finite set.
They carry no input argument. The complementary projection removes the
constant and varying shifts of the overwritten edges. Enumeration uses
the powerset of the permitted edges, so the same construction works
for every intermediate scope including the empty one. Both projections use `LinearMap.pi`
with decidable membership, so they compute on any supplied module.
-/

namespace SHIGURE.Ariadne.Overwrite
universe u i v
variable (R : Type u) [CommRing R] (A : Type v) [AddCommGroup A] [Module R A]
  {E : Type i} [DecidableEq E] (K : Finset E)

/-- Extend the supplied concrete translations by zero off the written set. -/
def written : (↥K → A) →ₗ[R] (E → A) :=
  LinearMap.pi fun e => if h : e ∈ K then LinearMap.proj ⟨e,h⟩ else 0

/-- Retain exactly the translations on the untouched edges. -/
def retained : (E → A) →ₗ[R] (E → A) :=
  LinearMap.pi fun e => if e ∈ K then 0 else LinearMap.proj e

variable {A}

/-- Every specified coefficient is used at its own edge. -/
theorem written_mem (a : ↥K → A) (e : E) (h : e ∈ K) :
    written R A K a e = a ⟨e,h⟩ := by
  rw [written, LinearMap.pi_apply, dif_pos h]
  rfl

/-- No specified coefficient is read on an untouched edge. -/
theorem written_out (a : ↥K → A) (e : E) (h : e ∉ K) :
    written R A K a e = 0 := by
  rw [written, LinearMap.pi_apply, dif_neg h]
  rfl

/-- The original translation on an overwritten edge makes no contribution. -/
theorem retained_mem (t : E → A) (e : E) (h : e ∈ K) :
    retained R A K t e = 0 := by
  rw [retained, LinearMap.pi_apply, if_pos h]
  rfl

/-- Outside the overwritten set the entire original value is retained. -/
theorem retained_out (t : E → A) (e : E) (h : e ∉ K) :
    retained R A K t e = t e := by
  rw [retained, LinearMap.pi_apply, if_neg h]
  rfl

omit [DecidableEq E] in
/-- The explicit finite list of choices includes precisely the subsets
of the permission set and requires no enumeration of the ambient edge type. -/
theorem choices (S : Finset E) : K ∈ S.powerset ↔ K ⊆ S := Finset.mem_powerset

end SHIGURE.Ariadne.Overwrite

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open Overwrite

/-- The translation array after substituting a concrete output at (21.18). -/
def shiftsAfter (a : ↥K → A) (v : P) : Edge V → A :=
  written R A K a + retained R A K (D.translations v)

/-- The actual edge operation of Construction 21.27. -/
def overwrite (a : ↥K → A) (v : P) (e : Edge V) (x : A) : A :=
  D.M e x + D.shiftsAfter K a v e

/-- The translation of the substituted network has an affine part only on
the untouched edges. Its constant term includes the new values. -/
theorem shiftsAfter_affine (a : ↥K → A) (v : P) :
    D.shiftsAfter K a v =
      written R A K a + (retained R A K D.t₀ + retained R A K (D.T v)) := by
  rw [← map_add]
  rfl

/-- Evaluate a substituted operation using the original slope and new shift. -/
theorem overwrite_apply (a : ↥K → A) (v : P) (e : Edge V) (x : A) :
    D.overwrite K a v e x = D.M e x + D.shiftsAfter K a v e := rfl

/-- On every written edge (21.18) uses only the concrete value. -/
theorem shiftsAfter_mem (a : ↥K → A) (v : P) (e : Edge V) (h : e ∈ K) :
    D.shiftsAfter K a v e = a ⟨e,h⟩ := by
  rw [shiftsAfter, Pi.add_apply, written_mem R K a e h, retained_mem R K _ e h, add_zero]

/-- The shifts of all untouched operations are retained at the current input. -/
theorem shiftsAfter_out (a : ↥K → A) (v : P) (e : Edge V) (h : e ∉ K) :
    D.shiftsAfter K a v e = D.translations v e := by
  rw [shiftsAfter, Pi.add_apply, written_out R K a e h, retained_out R K _ e h, zero_add]

/-- Equation (21.18) on an edge in the designated set. -/
theorem overwrite_mem (a : ↥K → A) (v : P) (e : Edge V) (h : e ∈ K) (x : A) :
    D.overwrite K a v e x = D.M e x + a ⟨e,h⟩ := by
  rw [overwrite, D.shiftsAfter_mem K a v e h]

/-- Equation (21.18) on all other edges. -/
theorem overwrite_out (a : ↥K → A) (v : P) (e : Edge V) (h : e ∉ K) (x : A) :
    D.overwrite K a v e x = D.edge v e x := by
  rw [overwrite, D.shiftsAfter_out K a v e h]
  rfl

/-- The permitted scope does not affect the forbidden operations. -/
theorem overwrite_forbidden {S : Finset (Edge V)} (i : K ⊆ S)
    (a : ↥K → A) (v : P) (e : Edge V) (h : e ∉ S) :
    D.overwrite K a v e = D.edge v e :=
  funext (D.overwrite_out K a v e (fun he => h (i he)))

/-- A fixed part disjoint from the permitted scope retains the prescribed
operation on each of its edges, even when that operation depends on input. -/
theorem overwrite_fixed {S : Finset (Edge V)} (i : K ⊆ S)
    (U : Set (Edge V)) (fixed : ∀ e ∈ S, e ∉ U)
    (a : ↥K → A) (v : P) (e : Edge V) (h : e ∈ U) :
    D.overwrite K a v e = D.edge v e :=
  D.overwrite_forbidden K i a v e (fun he => fixed e he h)

/-- Neither replacement nor evaluation of the input changes the projected
linear map. It can be read as a difference of actual operations. -/
theorem overwrite_linear (a : ↥K → A) (v : P) (e : Edge V) (x : A) :
    D.overwrite K a v e x - D.overwrite K a v e 0 = D.M e x := by
  rw [overwrite, overwrite, map_zero, zero_add, add_sub_cancel_right]

/-- Reading a written edge at zero recovers exactly the specified number. -/
theorem overwrite_zero (a : ↥K → A) (v : P) (e : ↥K) :
    D.overwrite K a v e.val 0 = a e := by
  rw [D.overwrite_mem K a v e.val e.property, map_zero, zero_add]

end SHIGURE.Ariadne.Network.Primitives
