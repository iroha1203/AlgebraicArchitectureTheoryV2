import Formal.SHIGURE.Part4.Ariadne.PinContextDetect
import Formal.SHIGURE.Part4.Ariadne.PinPointExample
import Formal.SHIGURE.Part4.Ariadne.RepairLoopExample

/-! # The empty family in Proposition 11.10

Both regions are point environments on the same two loops. The face
requires equal translations and neither loop is fixed. This allows
two distinct points without changing any of the shared data.
-/

noncomputable section
namespace SHIGURE.Ariadne.Pin.Loops
open Quiver AffineTower CellExample
universe w i j

/-- In the example for Proposition 11.10, allowing both candidates
realizes every constant tuple by an actual shared repair. -/
theorem constant_permitted {k : Type w} [Field k] (a : k) :
    (fun _ => a) ∈ Set.range (value ReferenceExample.freeLayout (unit k) (unit k)
      (fun _ => 0) (fun _ => rfl) (S := Set.univ)) := by
  rw [mem_value_iff]
  refine ⟨?_, fun _ h => False.elim h, fun _ h => (h trivial).elim⟩
  intro f
  change shift k (0 : k) * (shift k a * 1 * 1) = shift k a * 1 * 1
  have z : shift k (0 : k) = 1 := AffineEquiv.ext fun x => zero_add x
  rw [z, one_mul]

/-- Proposition 11.10, counterexample. Over any field the two pinned
regions agree on every test in the empty family despite unequal images.
Any family containing the zero pin supplies a separating test. -/
theorem empty_family_counterexample (k : Type w) [Field k] :
    ∃ p q : Repair (frame (unit k) (unit k) cells (fun _ => 0) (fun _ => rfl))
        ReferenceExample.freeLayout Set.univ,
      let f := output ReferenceExample.freeLayout (unit k) (unit k) (fun _ => 0)
        (fun _ => rfl) p
      let g := output ReferenceExample.freeLayout (unit k) (unit k) (fun _ => 0)
        (fun _ => rfl) q
      Set.range f = {fun _ => (0 : k)} ∧ Set.range g = {fun _ => (1 : k)} ∧
      Set.range f ≠ Set.range g ∧
      (∀ (X : Empty → Type i) (ext : ∀ e, X e → Edge (SingleObj Bool) → k) (e : Empty),
        Nonempty (Join f (ext e)) ↔ Nonempty (Join g (ext e))) ∧
      (∀ (E : Type j) (X : E → Type i) (ext : ∀ e, X e → Edge (SingleObj Bool) → k),
        (∃ e, Set.range (ext e) = Set.range f) →
        ∃ e, Nonempty (Join f (ext e)) ∧ ¬ Nonempty (Join g (ext e))) := by
  obtain ⟨p, hp⟩ := constant_permitted (0 : k)
  obtain ⟨q, hq⟩ := constant_permitted (1 : k)
  refine ⟨p, q, ?_⟩
  intro f g
  have hf : Set.range f = {fun _ => (0 : k)} := by
    unfold f
    rw [singleton, hp]
  have hg : Set.range g = {fun _ => (1 : k)} := by
    unfold g
    rw [singleton, hq]
  have h0 : (fun _ => (0 : k)) ∈ Set.range f := by
    rw [hf, Set.mem_singleton_iff]
  have h1 : (fun _ => (0 : k)) ∉ Set.range g := by
    rw [hg, Set.mem_singleton_iff]
    exact fun h => zero_ne_one (congrFun h ⟨vertex, vertex, false⟩)
  refine ⟨hf, hg, fun h => h1 (h ▸ h0), fun _ _ e => Empty.elim e, ?_⟩
  rintro E X ext ⟨e, he⟩
  refine ⟨e, ?_⟩
  rw [join_iff, join_iff, he]
  refine ⟨⟨_, h0, h0⟩, ?_⟩
  rintro ⟨v, hv, hv'⟩
  rw [hf, Set.mem_singleton_iff] at hv'
  exact h1 (hv' ▸ hv)

end SHIGURE.Ariadne.Pin.Loops
