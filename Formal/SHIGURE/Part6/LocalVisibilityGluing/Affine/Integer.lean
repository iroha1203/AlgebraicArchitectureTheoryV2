import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Algorithm

/-! # Integer completion with no global origin

Tests for Proposition 20.26 using Lemma 21.24.

## Implementation notes

One patch permits all even integers and the other all odd integers.
The local Law equations vanish identically. The public matrix either
reads the entire shared integer or suppresses it. In the first case
the public system is inconsistent and the choice is sufficient. In the
second case the procedure must return a false match of actual tuples.
-/

namespace SHIGURE.LocalVisibility.Affine.Examples

open Matrix Smith

/-- Two lattices with a common coordinate but disjoint underlying sets. -/
abbrev parity : Data ℤ (Fin 2) (Fin 1) where
  n _ := 1
  m _ := 1
  p _ := 1
  system i := ⟨fun _ => i.val, Matrix.of fun _ _ => 2, 0, 0⟩
  left _ := 0
  right _ := 1
  w _ := 1
  first _ := 1
  second _ := 1

/-- Each Law equation holds everywhere on its lattice. -/
theorem parity_law (i : Fin 2) (x : parity.X i) : x ∈ parity.F i :=
  (parity.mem_F i x).mpr (Matrix.zero_mulVec _)

/-- A concrete origin of the product exists. Its endpoints are 0 and 1. -/
def parityOrigin (i : Fin 2) : parity.F i :=
  ⟨parity.candidate i 0, parity_law _ _⟩

/-- The shared integer has the prescribed parity for every candidate. -/
theorem parity_value (i : Fin 2) (x : parity.X i) :
    ∃ z : ℤ, x.val 0 = i.val + 2 * z := by
  obtain ⟨t, ht⟩ := x.property
  refine ⟨t 0, ?_⟩
  rw [← ht]
  change (i.val : ℤ) + ((Matrix.of fun (_ _ : Fin 1) => (2 : ℤ)) *ᵥ t) 0 = _
  simp [Matrix.mulVec, dotProduct]

/-- Actual agreement would identify an even number with an odd number. -/
theorem parity_never_matches (x : ∀ i, parity.F i) : x ∉ parity.shared.actual parity.F := by
  intro h
  have he := (parity.mem_actual x).mp h 0
  change (1 : Mat ℤ 1 1) *ᵥ (x 0).val.val = (1 : Mat ℤ 1 1) *ᵥ (x 1).val.val at he
  rw [Matrix.one_mulVec, Matrix.one_mulVec] at he
  obtain ⟨s, hs⟩ := parity_value 0 (x 0).val
  obtain ⟨t, ht⟩ := parity_value 1 (x 1).val
  have hv : (x 0).val.val 0 = (x 1).val.val 0 := congrFun he 0
  rw [hs, ht] at hv
  omega

/-- The local readings are sufficient for the local residuals. -/
theorem parity_visible (i : Fin 2) :
    Visible (parity.r (b := fun _ => 1) (fun _ => 1) i) (parity.e i) := by
  apply (visible_iff _ _).mpr
  intro x y _
  have hx : parity.e i x = 0 := parity_law i x
  have hy : parity.e i y = 0 := parity_law i y
  exact hx.trans hy.symm

/-- Reading the whole shared value gives a faithful test with no public match. -/
theorem parity_public_empty :
    parity.shared.published parity.F (parity.u (q := fun _ => 1) (fun _ => 1)) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  apply parity_never_matches x
  apply (parity.mem_actual x).mpr
  intro d
  have he := (parity.mem_published _ x).mp hx d
  simpa only [Matrix.one_mulVec] using he

/-- The public solver detects integer inconsistency despite local solvability. -/
theorem parity_public_none :
    solvePublic (parity.packFamily parityOrigin) (parity.generators integerStrategy)
      parity.differenceMatrix (blocks parity.w (q := fun _ => 1) (fun _ => 1))
      integerStrategy = none :=
  (parity.solvePublic_none_iff_empty integerStrategy (q := fun _ => 1)
    (fun _ => 1) parityOrigin).mpr parity_public_empty

/-- The complete procedure accepts the identity reading without a global origin. -/
theorem parity_success :
    ∃ h, parity.check integerStrategy (b := fun _ => 1) (q := fun _ => 1)
      (fun _ => 1) (fun _ => 1) = .inl h := by
  apply (parity.check_success_iff _ _ _).mpr
  refine ⟨parity_visible, (parity.shared.faithful_iff _ _).mpr ?_⟩
  rw [parity_public_empty]
  exact fun _ h => h.elim

/-- The constant shared reading leaves a false match, and the procedure
returns a tuple rather than a local visibility failure. -/
theorem parity_failure :
    ∃ x, parity.check integerStrategy (b := fun _ => 1) (q := fun _ => 1)
      (fun _ => 1) (fun _ => 0) = .inr (.inr x) := by
  cases parity.check integerStrategy (b := fun _ => 1) (q := fun _ => 1)
      (fun _ => 1) (fun _ => 0) with
  | inl h =>
    apply False.elim
    apply parity_never_matches parityOrigin
    apply (parity.shared.faithful_iff _ _).mp h.2
    apply (parity.mem_published _ _).mpr
    intro d
    rw [Matrix.zero_mulVec, Matrix.zero_mulVec]
  | inr v =>
    cases v with
    | inl p => exact (parity.badPair_not_visible _ p parity_visible).elim
    | inr x => exact ⟨x, rfl⟩

end SHIGURE.LocalVisibility.Affine.Examples
