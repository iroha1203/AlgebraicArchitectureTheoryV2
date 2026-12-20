import Formal.SHIGURE.Part6.RepairObservation.Restore.Columns
import Formal.SHIGURE.Part6.RepairObservation.Linear.Output
import Formal.SHIGURE.Part6.ObservationSufficiency.Factorization
import Mathlib.Tactic.Abel

/-! # A common numerical correction with distinct restored tables

The final distinction in Proposition 21.9(4) already occurs on a single
affine loop. Its translation is the hidden input v. The face comparison
subtracts v + 1, so all inputs need the same correction 1.

## Implementation notes

The loop is compared with the empty path. Specifying both primitive
translations verifies the common answer by an actual face evaluation.
The finite tables are obtained by evaluating those same operations.
-/

namespace SHIGURE.Ariadne.Network.TableExample
open Quiver

/-- A single named, always allowed loop. -/
def quiver : Quiver.{0} Unit := ⟨fun _ _ => Unit⟩

attribute [local instance] quiver

/-- The comparison on the loop is the only face. -/
def cells : Cells.{0,0,0,0} Unit where
  F := Unit
  src _ := ()
  tgt _ := ()
  left _ := Path.nil.cons ()
  right _ := Path.nil
  G := Empty
  start := Empty.elim
  finish := Empty.elim
  initial g := nomatch g
  final g := nomatch g
  upper g := nomatch g
  lower g := nomatch g

/-- The table has a single edge row. -/
def order : Fin 1 ≃ Edge Unit where
  toFun _ := ⟨(), (), ()⟩
  invFun _ := 0
  left_inv _ := Subsingleton.elim _ _
  right_inv e := by
    rcases e with ⟨⟨⟩, ⟨⟩, (_ : Unit)⟩
    rfl

variable (k : Type*) [Field k]
local notation "U" => Fin 1 → k

/-- The loop adds v, and the face comparison subtracts v + 1. -/
def data : Primitives k (U) (U) cells where
  M _ := LinearEquiv.refl k (U)
  t₀ := 0
  T := LinearMap.pi fun _ => LinearMap.id
  c₀ := -1
  C := LinearMap.pi fun _ => -LinearMap.id

/-- The corresponding numerical equation has zero input coefficient. -/
def system : Correction k (U) (U) (U) := ⟨LinearMap.id, 0, 1⟩

/-- The face evaluated on an arbitrary state has error h − 1 after
applying the putative correction h. -/
theorem comparison (v h y : U) :
    (data k).compare v () (h + (data k).edge v (order 0) y) = y + (h - 1) := by
  change (-1 + -v) + (h + (y + (0 + v))) = _
  abel

/-- The numerical test in (21.4) is exactly the face Law on all states. -/
theorem valid_iff (v h : U) :
    (system k).Valid v (some h) ↔
      ∀ y, (data k).compare v () (h + (data k).edge v (order 0) y) = y := by
  change h = 1 + 0 ↔ _
  rw [add_zero]
  simp only [comparison, add_eq_left, sub_eq_zero, forall_const]

/-- The correction is already available before making any observation. -/
theorem common_correction :
    Query.Selects (fun _ : U => ()) (system k).Valid := by
  refine ⟨fun _ => some 1, fun v => (valid_iff k v 1).mpr ?_⟩
  intro y
  rw [comparison, sub_self, add_zero]

/-- The zero correction fails the same Law even at the zero input. -/
theorem zero_invalid : ¬ (system k).Valid 0 (some 0) := by
  intro h
  have hv := (valid_iff k 0 0).mp h 0
  rw [comparison, zero_add, sub_eq_zero] at hv
  exact zero_ne_one (congrFun hv 0)

/-- With the very same correction, the actual tables at zero and one
are different already in their first column. -/
theorem different_tables :
    affineTable order (fun _ => 1) ((data k).edge 0) ≠
      affineTable order (fun _ => 1) ((data k).edge 1) := by
  intro eq
  have hf := affineTable_origin order (fun _ => 1) ((data k).edge 0) eq (order 0)
  change (0 : U) + (0 + 0) = 0 + (0 + 1) at hf
  simp only [zero_add] at hf
  exact zero_ne_one (congrFun hf 0)

/-- The observation that suffices for the numerical answer fails to
determine the requested table of all corrected coordinates. -/
theorem no_common_table :
    ¬ Query.Sufficient (fun _ : U => ())
      (fun v => affineTable order (fun _ => 1) ((data k).edge v)) :=
  fun h => different_tables k (h (a := 0) (b := 1) rfl)

end SHIGURE.Ariadne.Network.TableExample
