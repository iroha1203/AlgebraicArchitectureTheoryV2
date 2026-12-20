import Formal.SHIGURE.Part6.OverwritePareto.Network.Laws

/-! # Translating existing operations and choosing new linear parts

## Implementation notes

Expressing a fixed replacement as an additive correction requires
subtracting the actual, possibly unknown, translation. Conversely,
if the written linear parts may be chosen, recompute every path with
the selected matrices. Equality on all states forces the face cores
to agree and yields the affine equation for that particular choice.
-/

namespace SHIGURE.Ariadne.Network.Primitives
open Quiver
universe u p v w t r s
variable {R : Type u} [CommRing R] {P : Type p} [AddCommGroup P] [Module R P]
  {A : Type v} [AddCommGroup A] [Module R A]
  {V : Type w} [Quiver.{t} V] {W : Cells.{w,t,r,s} V} [DecidableEq (Edge V)]
  (D : Primitives R P A W) (K : Finset (Edge V))
open Overwrite

/-- The input-dependent correction that would implement a concrete overwrite
by adding to the existing operations. -/
def asCorrection (a : ↥K → A) (v : P) : Edge V → A :=
  written R A K (fun e => a e - D.translations v e.val)

/-- Comparing both kinds of output before taking any path products. -/
theorem shiftsAfter_eq (a : ↥K → A) (v : P) :
    D.shiftsAfter K a v = D.translations v + D.asCorrection K a v := by
  funext e
  rw [Pi.add_apply, asCorrection]
  by_cases h : e ∈ K
  · rw [D.shiftsAfter_mem K a v e h, written_mem R K _ e h, add_comm, sub_add_cancel]
  · rw [D.shiftsAfter_out K a v e h, written_out R K _ e h, add_zero]

/-- The two kinds of output yield the same operations after subtracting
the original translations on the specified set. -/
theorem overwrite_add (a : ↥K → A) (v : P) (e : Edge V) (x : A) :
    D.overwrite K a v e x = D.asCorrection K a v e + D.edge v e x := by
  rw [D.overwrite_apply, D.shiftsAfter_eq, D.corrected_edge]

/-- A fixed concrete replacement gives the input-dependent correction
equation of Construction 21.1 under this substitution. -/
theorem laws_iff_correction
    (align : ∀ f, linearPart D.M (W.left f) = linearPart D.M (W.right f))
    (a : ↥K → A) (v : P) :
    D.Laws K a v ↔ faceMap D.M W (D.asCorrection K a v) = -D.delta v := by
  rw [D.laws_iff_evaluate, D.shiftsAfter_eq]
  exact corrected_laws_iff D.M W (D.translations v) (D.comparisons v)
    (D.asCorrection K a v) align

/-- Equality of the operations on all states forces the additional
core condition in the final paragraph of Theorem 21.28. -/
theorem alignment_of_laws (a : ↥K → A) (v : P) (h : D.Laws K a v) (f : W.F) :
    linearPart D.M (W.left f) = linearPart D.M (W.right f) := by
  have eq (z : A) := h f z
  simp only [D.compare_apply, D.run_overwrite, evaluate_eq] at eq
  have h₀ := eq 0
  rw [map_zero, map_zero, zero_add, zero_add] at h₀
  apply LinearEquiv.ext
  intro z
  have hz := eq z
  rw [add_left_comm, h₀] at hz
  exact add_right_cancel hz

/-- Replace the slopes only on the chosen edges. The associated maps
and intercept will be computed from the new path products. -/
def chooseSlopes (N : ↥K → A ≃ₗ[R] A) : Primitives R P A W :=
  { D with M := fun e => if h : e ∈ K then N ⟨e,h⟩ else D.M e }

/-- The variable-matrix extension uses exactly the supplied slope and
constant on every selected edge. -/
theorem chooseSlopes_mem (N : ↥K → A ≃ₗ[R] A) (a : ↥K → A) (v : P) (e : ↥K) (x : A) :
    (D.chooseSlopes K N).overwrite K a v e.val x = N e x + a e := by
  have hM : (D.chooseSlopes K N).M e.val = N e := dif_pos e.property
  rw [overwrite_mem _ K a v e.val e.property, hM]

/-- Even when slopes are selected, no term changes on the complement. -/
theorem chooseSlopes_out (N : ↥K → A ≃ₗ[R] A) (a : ↥K → A) (v : P)
    (e : Edge V) (he : e ∉ K) (x : A) :
    (D.chooseSlopes K N).overwrite K a v e x = D.edge v e x := by
  have hM : (D.chooseSlopes K N).M e = D.M e := dif_neg he
  rw [overwrite_out _ K a v e he, edge_apply, D.edge_apply, hM]
  rfl

/-- Theorem 21.28 with a specified choice of slopes. Both the core
condition and all three effective operators use this choice. -/
theorem chooseSlopes_iff (N : ↥K → A ≃ₗ[R] A) (a : ↥K → A) (v : P) :
    let G := D.chooseSlopes K N
    G.Laws K a v ↔
      (∀ f, linearPart G.M (W.left f) = linearPart G.M (W.right f)) ∧
      G.overwriteD K a = G.overwriteBase K + G.overwriteB K v := by
  intro G
  constructor
  · intro h
    have hM := G.alignment_of_laws K a v h
    exact ⟨hM, (G.laws_iff K hM a v).mp h⟩
  · exact fun h => (G.laws_iff K h.1 a v).mpr h.2

end SHIGURE.Ariadne.Network.Primitives
