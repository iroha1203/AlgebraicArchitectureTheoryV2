import Formal.SHIGURE.Part3.SemanticChanges.CompletionExamples.AffineProtocolHomEquivalence
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Pi.Basic

/-! # The actual protocol of Examples 7.11 and 12.8

## Implementation notes

We use the native arrows rather than only the scalar recurrence,
so that both local solutions give actual maps of the same protocol.
Taking the whole product retains all stages, including stage zero.
-/

noncomputable section
namespace SHIGURE.Alternating
open CategoryTheory SemanticChanges.AffineProtocol
universe u v w
variable {R : Type u} [CommRing R] {S : Type v} [CommRing S]


/-- The same prescribed sequence in every coefficient ring. -/
def input (R : Type u) [CommRing R] (n : ℕ) : R := if n % 2 = 0 then 1 else 0

/-- The difference operator of (13.4) on the full product. -/
def diff (R : Type u) [CommRing R] : (ℕ → R) →+ (ℕ → R) where
  toFun c n := c n - 2 * c (n+1)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add,add_sub_add_comm]

/-- Keep precisely the solutions of the operation-preservation problem. -/
abbrev Lifts (R : Type u) [CommRing R] := Solutions (fun _ => (0 : R)) (input R)

/-- The translation group is the actual kernel, including at the overlap. -/
abbrev Group (R : Type u) [CommRing R] := (diff R).ker

/-- The two presentations of the solution condition agree at every stage. -/
theorem solution (c : ℕ → R) :
    IsSolution (fun _ => (0 : R)) (input R) c ↔ diff R c = input R := by
  rw [funext_iff]
  exact forall_congr' fun n => by rw [sub_zero]; rfl

/-- Each sequence represents a unique native arrow, with no linearity assumption. -/
def arrows (R : Type u) [CommRing R] :
    (fixedModel R (fun _ => 0) ⟶ fixedModel R (input R)) ≃ Lifts R :=
  protocolHomEquiv

end SHIGURE.Alternating
