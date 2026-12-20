import Formal.SHIGURE.Part6.OverwritePareto.Network.Parallel
import Formal.SHIGURE.Part6.OverwritePareto.Plans.Written

/-! # A numerical table for the parallel translations of Example 21.29

## Implementation notes

Use one coordinate per state, input and face, retaining the original
edge names. Both unmodified edges carry the same unknown shift. With
only the first edge prescribed the answer must communicate this shift.
These are also direct tests of the physical output before elimination.
-/

namespace SHIGURE.Ariadne.Overwrite.FiniteParallel

open Quiver Network Primitives SHIGURE.Overwrite.Pareto
open scoped SHIGURE.Ariadne.Overwrite

/-- The table of names used to enumerate each scope. -/
def key : Edge Unit ↪ Bool where
  toFun e := e.2.2
  inj' := by
    rintro ⟨⟨⟩, ⟨⟩, x⟩ ⟨⟨⟩, ⟨⟩, y⟩ h
    change x = y at h
    rw [h]

/-- The sole face contributes its sole coordinate. -/
def rows : Fin 1 ≃ Parallel.cells.F × Fin 1 where
  toFun i := ((), i)
  invFun z := z.2
  left_inv _ := rfl
  right_inv z := by obtain ⟨⟨⟩, i⟩ := z; rfl

variable (R : Type*) [CommRing R]

/-- Original data of the one-dimensional instance of Example 21.29. -/
def data : Primitives R (Fin 1 → R) (Fin 1 → R) Parallel.cells where
  M _ := LinearEquiv.refl R _
  t₀ := 0
  T := LinearMap.pi fun _ => LinearMap.id
  c₀ := 0
  C := 0

/-- Both slope products are identity. -/
theorem check [DecidableEq R] : (data R).checkSlopes rows = true :=
  ((data R).checkSlopes_iff rows).mpr fun _ => rfl

/-- Writing only the first edge forces the given value on that edge. -/
theorem first_write (v : Fin 1 → R) (a : ↥first → Fin 1 → R) :
    (data R).Writes first v (some a) ↔ a fv = v := by
  rw [writes_some]
  change (∀ _ : Unit, ∀ x : Fin 1 → R, (0 + 0) + (x + (data R).shiftsAfter first a v f) =
    x + (data R).shiftsAfter first a v g) ↔ _
  rw [Primitives.shiftsAfter_mem _ first a v f (by decide),
    Primitives.shiftsAfter_out _ first a v g (by decide)]
  have hg : (data R).translations v g = v := zero_add v
  rw [hg]
  constructor
  · intro h
    simpa only [zero_add] using h () 0
  · intro h _ x
    rw [zero_add, zero_add]
    exact congrArg (x + ·) h

/-- No input permits a negative reply at this designation. -/
theorem no_failure (v : Fin 1 → R) : ¬ (data R).Writes first v none := by
  rw [writes_none]
  intro h
  exact h ⟨fun _ => v, ((data R).writes_some first v _).mp ((first_write R v _).mpr rfl)⟩

/-- With both values chosen to be zero the very same answer works
for all inputs. -/
theorem both_write (v : Fin 1 → R) : (data R).Writes both v (some 0) := by
  rw [writes_some]
  change ∀ _ : Unit, ∀ x : Fin 1 → R, (0 + 0) + (x + (data R).shiftsAfter both 0 v f) =
    x + (data R).shiftsAfter both 0 v g
  intro _ x
  rw [zero_add, zero_add, Primitives.shiftsAfter_mem _ both _ v f (by decide),
    Primitives.shiftsAfter_mem _ both _ v g (by decide)]
  rfl

end SHIGURE.Ariadne.Overwrite.FiniteParallel
