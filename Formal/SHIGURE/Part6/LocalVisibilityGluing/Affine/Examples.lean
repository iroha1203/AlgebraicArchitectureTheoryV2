import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Algorithm
import Formal.SHIGURE.Part6.LocalVisibilityGluing.Affine.Field

/-! # Visibility and empty local solution sets

Tests of Proposition 20.26 over an effective field.

## Implementation notes

Two local equations prescribe the same scalar twice, with targets 0
and 1. The local solution sets are empty. The matching condition is
thus automatic, while visibility of the first residual still requires
distinguishing candidates. The two decisions test both orders of this
distinction from the original finite matrices.
-/

namespace SHIGURE.LocalVisibility.Affine.Examples

open Matrix Smith
universe u
variable (K : Type u) [Field K]

/-- A field line on each patch with equations `x = 0` and `x = 1`. -/
abbrev incompatible : Data K (Fin 2) (Fin 1) where
  n _ := 1
  m _ := 1
  p _ := 2
  system _ := ⟨0, 1, Matrix.of fun _ _ => 1, fun j => if j = 0 then 0 else 1⟩
  left _ := 0
  right _ := 1
  w _ := 1
  first _ := 1
  second _ := 1

/-- The repeated coefficient rows prevent a local solution. -/
theorem incompatible_empty (i : Fin 2) : IsEmpty ((incompatible K).F i) := by
  constructor
  intro x
  have h := ((incompatible K).mem_F i _).mp x.property
  have h₀ : (Matrix.of (fun (_ : Fin 2) (_ : Fin 1) => (1 : K)) *ᵥ x.val.val) 0 = 0 :=
    congrFun h 0
  have h₁ : (Matrix.of (fun (_ : Fin 2) (_ : Fin 1) => (1 : K)) *ᵥ x.val.val) 1 = 1 :=
    congrFun h 1
  exact zero_ne_one (h₀.symm.trans h₁)

/-- The first residual still reads the full scalar on all candidates. -/
theorem incompatible_first (i : Fin 2) (a : K) :
    (incompatible K).e i ((incompatible K).candidate i (fun _ => a)) 0 = a := by
  change (Matrix.of (fun (_ : Fin 2) (_ : Fin 1) => (1 : K)) *ᵥ
    (0 + (1 : Mat K 1 1) *ᵥ (fun _ => a))) 0 - 0 = a
  rw [Matrix.one_mulVec, zero_add, sub_zero]
  simp [Matrix.mulVec, dotProduct]

/-- Suppressing the scalar leaves a local failure despite empty solution sets. -/
theorem incompatible_hidden (i : Fin 2) :
    ¬ Visible ((incompatible K).r (b := fun _ => 1) (fun _ => 0) i) ((incompatible K).e i) := by
  apply not_visible_of_pair (x := (incompatible K).candidate i (fun _ => 0))
    (y := (incompatible K).candidate i (fun _ => 1))
  · unfold Data.r
    rw [Matrix.zero_mulVec, Matrix.zero_mulVec]
  · intro he
    have hh := congrFun he 0
    rw [incompatible_first, incompatible_first] at hh
    exact zero_ne_one hh

/-- An injective initial publication still reveals the entire residual. -/
theorem incompatible_visible (i : Fin 2) :
    Visible ((incompatible K).r (b := fun _ => 1) (fun _ => 1) i) ((incompatible K).e i) := by
  apply (visible_iff _ _).mpr
  intro x y h
  change (1 : Mat K 1 1) *ᵥ x.val = (1 : Mat K 1 1) *ᵥ y.val at h
  rw [Matrix.one_mulVec, Matrix.one_mulVec] at h
  exact congrArg _ (Subtype.ext h)

variable (zero : ∀ x : K, Decidable (x = 0))

/-- The success branch for visible evaluations and an empty product. -/
theorem incompatible_success :
    letI := eqOfZeroTest zero
    ∃ h, (incompatible K).check (fieldStrategy K) (b := fun _ => 1) (q := fun _ => 1)
      (fun _ => 1) (fun _ => 0) = .inl h := by
  letI := eqOfZeroTest zero
  exact ((incompatible K).check_success_iff _ _ _).mpr
    ⟨incompatible_visible K, (incompatible K).faithful_of_empty (incompatible_empty K 0) _⟩

/-- The failure branch recovers a local pair even when there is no tuple
that could witness a matching failure. -/
theorem incompatible_failure :
    letI := eqOfZeroTest zero
    ∃ p, (incompatible K).check (fieldStrategy K) (b := fun _ => 1) (q := fun _ => 1)
      (fun _ => 0) (fun _ => 0) = .inr (.inl p) := by
  letI := eqOfZeroTest zero
  cases (incompatible K).check (fieldStrategy K) (b := fun _ => 1) (q := fun _ => 1)
      (fun _ => 0) (fun _ => 0) with
  | inl h => exact (incompatible_hidden K 0 (h.1 0)).elim
  | inr v =>
    cases v with
    | inl p => exact ⟨p, rfl⟩
    | inr x => exact ((incompatible_empty K 0).false (x.val 0)).elim

end SHIGURE.LocalVisibility.Affine.Examples
