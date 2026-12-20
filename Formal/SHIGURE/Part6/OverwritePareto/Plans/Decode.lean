import Formal.SHIGURE.Part6.OverwritePareto.Pareto.Feasible

/-! # Decoding a Pareto plan in physical coordinates

## Implementation notes

The numerical solver returns an ordered array. The bijection with
assignments on the actual edge names is independent of the input.
Using its inverse on a putative selection proves that decoding does
not turn an insufficient observation into a sufficient one.
-/

namespace SHIGURE.Overwrite.Pareto

open Query Query.Decision

universe u i w e z z'
variable {U : Type u} {J : Type i} {A : J → Type w} {S : Type e}
  {Z : S → Type z} {Y : S → Type z'} (oracle : Solver A Z)
  (decode : ∀ s, Z s ≃ Y s)

/-- Decode only the reply to the original history, keeping both
a failed schedule and an undefined history result unchanged. -/
def decoded : Solver A Y :=
  fun s js => (oracle s js).map fun d h => (d h).map (decode s)

/-- A successful decoded plan has exactly the original schedule. -/
theorem decoded_some (s : S) (js : List J) (g : History A → Option (Y s)) :
    decoded oracle decode s js = some g ↔
      ∃ d, oracle s js = some d ∧ (fun h => (d h).map (decode s)) = g :=
  Option.map_eq_some_iff

/-- Changing coordinates preserves a rejected schedule in both directions. -/
theorem decoded_none (s : S) (js : List J) :
    decoded oracle decode s js = none ↔ oracle s js = none :=
  Option.map_eq_none_iff

variable {oracle} [DecidableEq J] {q : ∀ j, U → A j}
  {valid : ∀ s, U → Z s → Prop} {physical : ∀ s, U → Y s → Prop}

/-- Theorem 21.34. An input-independent bijection of outputs transports
the test, as well as the actual decoder on realized histories. -/
theorem Solves.decoded (h : Solves q valid oracle)
    (equiv : ∀ s x a, valid s x a ↔ physical s x (decode s a)) :
    Solves q physical (Pareto.decoded oracle decode) where
  none_iff s js := by
    rw [decoded_none, h.none_iff]
    apply not_congr
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨fun a => decode s (f a), fun x => (equiv s x _).mp (hf x)⟩
    · rintro ⟨f, hf⟩
      refine ⟨fun a => (decode s).symm (f a), fun x => (equiv s x _).mpr ?_⟩
      rw [Equiv.apply_symm_apply]
      exact hf x
  sound s js g hg x := by
    obtain ⟨d, hd, rfl⟩ := (decoded_some oracle decode s js g).mp hg
    obtain ⟨a, ha, hv⟩ := h.sound s js d hd x
    exact ⟨decode s a, congrArg (Option.map (decode s)) ha, (equiv s x a).mp hv⟩

end SHIGURE.Overwrite.Pareto
