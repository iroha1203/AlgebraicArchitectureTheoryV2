import Formal.SHIGURE.Part6.OverwritePareto.Network.Independent
import Formal.SHIGURE.Part6.OverwritePareto.Network.Cancellation
import Formal.SHIGURE.Part6.OverwritePareto.Network.Output
import Formal.SHIGURE.Part6.RepairObservation.Network.Fixed
import Mathlib.Data.ZMod.Basic

/-! # Serial translations and physical outputs in Examples 21.29 and 21.33

## Implementation notes

The two operations of the first example are executed successively.
After calculating their equation, use an empty fixed part to exhibit
the full parameter family of Construction 21.1 for each diagram.
Over the two-element field, test both existence and impossibility on
actual functions, including when a permitted replacement is available.
-/

namespace SHIGURE.Ariadne.Overwrite
open Quiver Network
open scoped SHIGURE.Ariadne.Overwrite
universe u
variable (R : Type u) [CommRing R]

namespace Chain

/-- The serial path takes the first edge, then the second, and must
agree with the identity. -/
abbrev cells := diagram (fun _ : Unit => pathF.cons true) (fun _ => .nil)

/-- Only the upstream reference translation depends on the input. -/
def data : Primitives R R R cells where
  M _ := LinearEquiv.refl R R
  t₀ := 0
  T := LinearMap.single R (fun _ => R) f
  c₀ := 0
  C := 0

/-- The composite has the same core as the empty path. -/
theorem align (i : cells.F) :
    linearPart (data R).M (cells.left i) = linearPart (data R).M (cells.right i) :=
  identity_align R cells i

/-- The reference shift of the first edge is the input itself. -/
theorem initial_f (v : R) : (data R).translations v f = v := by
  change 0 + (Pi.single f v : Edge Unit → R) f = v
  rw [Pi.single_eq_same, zero_add]

/-- Example 21.29. The actual first operation adds the input. -/
theorem upstream (v x : R) : (data R).edge v f x = x + v := by
  rw [Primitives.edge, initial_f]
  rfl

/-- With only the last edge written, its actual action adds the supplied value. -/
theorem downstream (a : ↥second → R) (v x : R) :
    (data R).overwrite second a v g x = x + a gv := by
  rw [Primitives.overwrite_mem _ second a v g (by decide)]
  rfl

/-- The serial law is the vanishing of the sum of the two final shifts. -/
theorem laws_iff (K : Finset (Edge Unit)) (a : ↥K → R) (v : R) :
    (data R).Laws K a v ↔
      (data R).shiftsAfter K a v f + (data R).shiftsAfter K a v g = 0 := by
  change (∀ _ : Unit, ∀ x : R, (0 + 0) + (x + (data R).shiftsAfter K a v f +
    (data R).shiftsAfter K a v g) = x) ↔ _
  constructor
  · intro h
    simpa only [zero_add] using h () 0
  · intro h _ x
    rw [zero_add, zero_add, add_assoc, h, add_zero]

/-- Overwriting only the downstream edge retains the upstream unknown. -/
theorem second_iff (a : ↥second → R) (v : R) : (data R).Laws second a v ↔ a gv = -v := by
  rw [laws_iff, Primitives.shiftsAfter_out _ second a v f (by decide),
    Primitives.shiftsAfter_mem _ second a v g (by decide), initial_f,
    add_comm, ← eq_neg_iff_add_eq_zero]
  exact Iff.rfl

/-- The same forced output follows from the computed effective equation. -/
theorem equation_second_iff (a : ↥second → R) (v : R) :
    (data R).overwriteD second a =
      (data R).overwriteBase second + (data R).overwriteB second v ↔ a gv = -v :=
  ((data R).laws_iff second (align R) a v).symm.trans (second_iff R a v)

/-- The input matrix really retains the upstream column with a minus sign. -/
theorem effective_second (v : R) : (data R).overwriteB second v () = -v := by
  change -(0 : R) - (((0 + retained R R second ((data R).T v) f) +
    retained R R second ((data R).T v) g) - 0) = -v
  rw [retained_out R _ _ f (by decide), retained_mem R _ _ g (by decide)]
  change -0 - (((0 + (Pi.single f v : Edge Unit → R) f) + 0) - 0) = -v
  rw [Pi.single_eq_same, neg_zero, zero_add, add_zero, sub_zero, zero_sub]

/-- When both edges are written, the effective input operator vanishes. -/
theorem effective_both : (data R).overwriteB both = 0 := by
  apply LinearMap.ext
  intro v
  apply (data R).overwriteB_eq_zero both v rfl
  intro e he
  rcases edge_cases e with rfl | rfl
  · exact (he fb.property).elim
  · exact (he gb.property).elim

/-- Writing both edges imposes only the zero-sum constraint. -/
theorem both_iff (a : ↥both → R) (v : R) : (data R).Laws both a v ↔ a fb + a gb = 0 := by
  rw [laws_iff, Primitives.shiftsAfter_mem _ both a v f (by decide),
    Primitives.shiftsAfter_mem _ both a v g (by decide)]
  exact Iff.rfl

/-- The calculated equation has precisely the zero-sum solutions. -/
theorem equation_both_iff (a : ↥both → R) (v : R) :
    (data R).overwriteD both a =
      (data R).overwriteBase both + (data R).overwriteB both v ↔ a fb + a gb = 0 :=
  ((data R).laws_iff both (align R) a v).symm.trans (both_iff R a v)

/-- Both operations can be replaced by the identity for every input. -/
theorem both_identity (v : R) :
    (data R).Laws both 0 v ∧ ∀ e x, (data R).overwrite both 0 v e x = x := by
  refine ⟨(both_iff R 0 v).mpr (add_zero 0), ?_⟩
  intro e x
  have he : e ∈ both := by rcases edge_cases e with rfl | rfl <;> decide
  rw [Primitives.overwrite_mem _ both 0 v e he, Pi.zero_apply, add_zero]
  rfl

end Chain

/-- The examples have no previously fixed constraints. -/
def noFixed (W : Cells Unit) : Closed W where
  vertices := ∅
  edges := ∅
  faces := ∅
  triples := ∅
  edge _ h := False.elim h
  face _ h := False.elim h
  triple _ h := False.elim h

/-- Every parameter of each of these actual diagrams belongs to the
whole common kernel in Construction 21.1. -/
theorem full_input {B : Type} {l r : B → Path () ()}
    (D : Primitives R R R (diagram l r)) : D.input (noFixed _) = ⊤ := by
  apply top_unique
  intro v _
  apply (D.mem_input _ v).mpr
  exact ⟨fun _ h => False.elim h, funext fun i => Empty.elim i⟩

/-- Example 21.33. A physical replacement exists at the first input. -/
theorem physical_zero :
    let D := Independent.data (ZMod 2)
    D.IsReplacement first 0 (D.overwrite first (fun _ => 1) 0) := by
  intro D
  exact (D.isReplacement_iff first _ 0).mpr
    ((Independent.first_iff _ _ _).mpr ⟨rfl,rfl⟩)

/-- Example 21.33. The same scope admits no actual functions at the second input. -/
theorem physical_one (u : Edge Unit → ZMod 2 → ZMod 2) :
    ¬ (Independent.data (ZMod 2)).IsReplacement first 1 u := by
  intro h
  have a := (Independent.data (ZMod 2)).operationValues first 1 ⟨u,h⟩
  exact one_ne_zero ((Independent.first_iff _ _ _).mp a.property).2

/-- The two-element field realizes the loss of cancellation in the middle
row of the table of Example 21.29. -/
theorem cancellation_lost (a : ↥first → ZMod 2) :
    ¬ ∀ v, (Parallel.data (ZMod 2)).Laws first a v :=
  fun h => Parallel.no_common_first _ a ⟨h 0, h 1⟩

end SHIGURE.Ariadne.Overwrite
