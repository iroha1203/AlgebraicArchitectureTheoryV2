import Formal.SHIGURE.Part6.RepairObservation.Restore.Equation
import Formal.SHIGURE.Part6.RepairObservation.Plans.Tables

/-! # The field solver on a specified finite chart

Proposition 21.9. The numerical procedure uses the computed matrices
of the original equation. Its actual requests are evaluations on the
original known-information fiber.

## Implementation notes

Change the input type of a decoder by a surjection. This keeps every
possible history, including the empty history, so rejection is preserved
as well as acceptance. Apply the result to the chart of the whole known
fiber. Only the finite rows are sent to the equation solver.
-/

namespace SHIGURE.Query.Enumeration
open Decision

/-- Reindexing the inputs without losing a single one preserves the
exact static test as well as the execution of the returned decoder. -/
theorem Decodes.pullback {U W J Z : Type*} [DecidableEq J] {A : J → Type*}
    {q : ∀ j, U → A j} {valid : U → Z → Prop} {oracle : Decoder A Z}
    (h : Decodes q valid oracle) (f : W → U) (hf : Function.Surjective f) :
    Decodes (fun j w => q j (f w)) (fun w => valid (f w)) oracle where
  none_iff js := by
    rw [h.none_iff, selects_iff_common, selects_iff_common]
    apply not_congr
    constructor
    · intro ok x
      obtain ⟨z, hz⟩ := ok (f x)
      exact ⟨z, fun y hy => hz (f y) hy⟩
    · intro ok x
      obtain ⟨x, rfl⟩ := hf x
      obtain ⟨z, hz⟩ := ok x
      refine ⟨z, fun y hy => ?_⟩
      obtain ⟨y, rfl⟩ := hf y
      exact hz y hy
  sound js d yes w := h.sound js d yes (f w)

end SHIGURE.Query.Enumeration

namespace SHIGURE.Correction
open Matrix Query Query.Decision Query.Enumeration Effective

variable {k X H Y I J : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup H] [Module k H] [AddCommGroup Y] [Module k Y]
  [AddCommGroup I] [Module k I] {n d t l : ℕ}
  (E : Correction k X H Y) (a : X ≃ₗ[k] (Fin n → k))
  (b : H ≃ₗ[k] (Fin d → k)) (c : Y ≃ₗ[k] (Fin t → k))
  (i : I ≃ₗ[k] (Fin l → k)) (L : X →ₗ[k] I) (s : I) (query : J → X →ₗ[k] k)

/-- Encode all original inputs satisfying the given known information. -/
def coordinateInputs :
    {v // L v = s} ≃ inputs (coordinateMatrix a i L) (i s) :=
  a.toEquiv.subtypeEquiv fun v => by
    change L v = s ↔ coordinateMatrix a i L *ᵥ a v = i s
    rw [coordinateMatrix_encode, i.injective.eq_iff]

/-- No extra choice of a point is used in encoding the input fiber. -/
theorem coordinateInputs_val (v : {v // L v = s}) :
    (coordinateInputs a i L s v).val = a v.val := rfl

/-- The original scalar replies are already the replies to the computed
matrix questions, without evaluating the unqueried rows. -/
theorem coordinateInputs_probe (v : {v // L v = s}) (j : J) :
    probes (coordinateRows a query) j (coordinateInputs a i L s v).val =
      query j v.val := by
  rw [probes_apply, coordinateInputs_val, coordinateRows_mulVec, a.symm_apply_apply]

section Ordered
variable [DecidableEq k] [LinearOrder J]

/-- Proposition 21.9. Use the elimination algorithm with the matrices
extracted from these four charts, the known value and the named probes. -/
def coordinateDecoder : Decoder (fun _ : J => k) (Option (Fin d → k)) :=
  fieldNumerical (coordinateMatrix b c E.D) (coordinateMatrix a c E.B) (c E.b)
    (coordinateMatrix a i L) (i s) (coordinateRows a query)

/-- The decoder test is exact on the original known-information fiber.
Its successful outputs are valid at the actual input in finite coordinates. -/
theorem coordinateDecoder_decodes :
    Decodes (fun j (v : {v // L v = s}) => query j v.val)
      (fun v => (E.inCoordinates a b c).Valid (a v.val))
      (E.coordinateDecoder a b c i L s query) := by
  have h := (fieldNumerical_decodes (coordinateMatrix b c E.D) (coordinateMatrix a c E.B)
    (c E.b) (coordinateMatrix a i L) (i s) (coordinateRows a query)).pullback
    (coordinateInputs a i L s) (coordinateInputs a i L s).surjective
  have e : (fun j v => ask (inputs (coordinateMatrix a i L) (i s))
      (probes (coordinateRows a query)) j (coordinateInputs a i L s v)) =
      fun j v => query j v.val :=
    funext fun j => funext fun v => coordinateInputs_probe a i L s query v j
  rw [e] at h
  exact h

end Ordered

local notation "Q" => (fun j (v : {v // L v = s}) => query j (Subtype.val v))
local notation "M" => E.inCoordinates a b c

/-- Transport any original numerical answer back to the computed matrix,
including its impossibility symbol. -/
theorem valid_encode_iff (v : X) (z : Option H) :
    (M).Valid (a v) (z.map b) ↔ E.Valid v z := by
  rw [E.valid_inCoordinates_iff]
  cases z <;> simp

/-- Numerical selection uses the same sets of names for the coordinates
as for the original equation, including multiple valid answers. -/
theorem coordinate_selects_iff (t : Set J) :
    Selects (observe Q t) (fun v => (M).Valid (a v.val)) ↔
      Selects (observe Q t) (fun v => E.Valid v.val) := by
  rw [selects_iff_common, selects_iff_common]
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := h x
    exact ⟨z.map b.symm, fun y hy => (E.valid_inCoordinates_iff a b c _ _).mp (hz y hy)⟩
  · intro h x
    obtain ⟨z, hz⟩ := h x
    exact ⟨z.map b, fun y hy => (E.valid_encode_iff a b c _ _).mpr (hz y hy)⟩

variable [DecidableEq k] [DecidableEq J] (cols : List J) (all : ∀ j, j ∈ cols)

/-- Run the complete field algorithm on the supplied chart. The table
order is computed from the names, and rejection returns two vectors. -/
def solveInCoordinates (all : ∀ j, j ∈ cols) :
    ((Fin n → k) × (Fin n → k)) ⊕ (List J × Rule (fun _ : J => k) (Option (Fin d → k))) :=
  solveNumerical (coordinateMatrix b c E.D) (coordinateMatrix a c E.B) (c E.b)
    (coordinateMatrix a i L) (i s) (coordinateRows a query) cols all

variable {js : List J} {rule : Rule (fun _ : J => k) (Option (Fin d → k))}
  (plan : E.solveInCoordinates a b c i L s query cols all = .inr (js, rule))

include plan

/-- Each run obtains a valid vector or the impossibility symbol from
the scalar replies of the original input within the returned budget. -/
theorem solveInCoordinates_runs (v : {v // L v = s}) :
    ∃ z, Runs Q rule v [] js z ∧ execute rule (fun j => query j v.val) [] js.length = some z ∧
      (M).Valid (a v.val) z := by
  letI := LocalVisibility.Affine.tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  exact (E.coordinateDecoder_decodes a b c i L s query).runs ((outcome_positive _ _ _ _).mp plan) v

/-- Even compared with adaptive procedures outputting original
corrections directly, the generated rule attains the minimum budget. -/
theorem solveInCoordinates_optimal :
    Correct Q (fun v => (M).Valid (a v.val)) rule ∧
      worstCount Q rule = js.length ∧
      worstCount Q rule = adaptiveCount Q (fun v => E.Valid v.val) := by
  letI := LocalVisibility.Affine.tableOrder cols all
  letI : DecidableEq J := LinearOrder.toDecidableEq
  have h := E.coordinateDecoder_decodes a b c i L s query
  have g : generate (E.coordinateDecoder a b c i L s query) cols = some (js, rule) :=
    (outcome_positive _ _ _ _).mp plan
  refine ⟨h.correct g, h.worst_eq all g, ?_⟩
  rw [h.worst_eq all g, ← h.static_eq all g]
  exact (staticCount_eq_minCount _ _ _ (fun t => E.coordinate_selects_iff a b c L s query t)).trans
    (E.numerical_staticCount query (Correction.known L s))

end SHIGURE.Correction
