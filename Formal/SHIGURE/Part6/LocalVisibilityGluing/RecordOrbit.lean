import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily
import Formal.SHIGURE.Part6.LocalVisibilityGluing.RuleOrbit

/-! # Reading actual targets from the fixed endpoint groupoid

Setting 20.18 with the identified source of Construction 8.8.

## Implementation notes

For records presented up to comparison, the base identification is part
of the data. We use the source fiber of the given change functor, then
take the set of target objects. In this presentation the domain of the
functor already consists of the allowed records. An additional subset of
that fiber can specify which rules are being considered.
-/

namespace SHIGURE.LocalVisibility

open CategoryTheory SemanticChanges ConstrainedChanges

universe u v a b o z
variable {C : Type u} [Groupoid.{v} C] {M : Type a} [Category.{b} M]
  (Φ : C ⥤ ChangeGroupoid M) (base : ModelGroupoid M)
  (H : Set (RecordEndpointFiber Φ .source base))

/-- The actual change underlying a record supplies its target object. -/
def recordTarget (t : RecordEndpointFiber Φ .source base) : ModelGroupoid M :=
  (Φ ⋙ target M).obj t.fst

/-- Reading a target forgets the identification of the source. -/
theorem recordTarget_eq (t : RecordEndpointFiber Φ .source base) :
    recordTarget Φ base t = (target M).obj (Φ.obj t.fst) := rfl

/-- The target image of allowed applications in the identified source fiber. -/
def recordOrbit : Set (ModelGroupoid M) :=
  targets H (recordTarget Φ base)

/-- In the whole allowed record groupoid a target is reached exactly
when some record has that target and the required source identification. -/
theorem mem_recordOrbit (x : ModelGroupoid M) :
    x ∈ recordOrbit Φ base Set.univ ↔
      ∃ c : C, Nonempty ((Φ ⋙ source M).obj c ≅ base) ∧ (Φ ⋙ target M).obj c = x := by
  constructor
  · rintro ⟨t, _, rfl⟩
    exact ⟨t.fst, ⟨t.iso⟩, rfl⟩
  · rintro ⟨c, ⟨i⟩, rfl⟩
    exact ⟨endpointFiberObj (Φ ⋙ source M) base c i, Set.mem_univ _, rfl⟩

/-- Visibility ignores repeated records and repeated choices of the
source identification whenever they reach the same target. -/
theorem visible_recordOrbit_iff {O : Type o} {Z : Type z}
    (r : recordOrbit Φ base H → O) (e : recordOrbit Φ base H → Z) :
    Visible r e ↔ Visible (r ∘ reached H (recordTarget Φ base))
      (e ∘ reached H (recordTarget Φ base)) :=
  visible_reached_iff _ _ r e

end SHIGURE.LocalVisibility
