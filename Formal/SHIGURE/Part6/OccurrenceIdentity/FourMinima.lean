import Formal.SHIGURE.Part6.OccurrenceIdentity.FourOccurrences
import Formal.SHIGURE.Part6.OccurrenceIdentity.OptimalAttributes

/-! # The two minima and the extra request in Example 17.12

## Implementation notes

The classes of a and d in the zero fiber give the lower bound in (17.5).
For sound readings, the observation and the initial reading of the successor
distinguish all three points of that fiber. An injection from `Fin 3` therefore
works for arbitrary attribute types, avoiding a finite enumeration of candidates.
With the extra request we rule out every sound family preserving the initial
reading, including families given independently of a product representation.
-/

namespace SHIGURE.Occurrence.FourOccurrences

open Cardinal Point

/-- Example 17.12, the two distinct classes over zero attain the supremum
in (17.5), even if the request is added. -/
theorem capacity_eq_two (r : Bool) :
    capacity (initial .unit) ((records r).vocabulary.agreement .unit) = 2 := by
  apply le_antisymm ((separates r).lower .unit |>.trans_eq mk_bool)
  refine le_trans ?_ (fiber_le_capacity _ _ ⟨false, a, rfl⟩)
  refine Cardinal.two_le_iff.mpr
    ⟨Quotient.mk _ ⟨a, rfl⟩, Quotient.mk _ ⟨d, rfl⟩, fun h => ?_⟩
  have e := Quotient.exact h
  exact Bool.false_ne_true ((agreement_iff r .unit a d).mp e)

/-- Example 17.12, the evaluation minimum is attained by the observation
column for either choice of the request. -/
theorem evaluation_minimum (r : Bool) :
    IsLeast {κ : Cardinal.{0} | ∃ (U : PUnit.{1} → Type) (u : ∀ s, Point → U s),
      (records r).vocabulary.Separates (records r).system initial u ∧ #(U .unit) = κ} 2 := by
  refine ⟨⟨fun _ => Bool, two, separates r, mk_bool⟩, ?_⟩
  rintro _ ⟨U, u, h, rfl⟩
  exact (capacity_eq_two r).symm.le.trans (h.lower .unit)

/-- Example 17.12, a sound product must distinguish a and b by their successors
and distinguish d from both by observation, all at the same initial value. -/
theorem injective_on_zero {U : PUnit.{1} → Type*} {u : ∀ s, Point → U s}
    (h : (records false).vocabulary.SoundProduct (records false).system initial u) :
    Set.InjOn (u .unit) {x | initial .unit x = false} := by
  intro x hx y hy e
  have hxy := (joint_iff (initial .unit) (u .unit) x y).mpr
    ⟨Eq.trans hx (Eq.symm hy), e⟩
  have stable := (Unary.functional_iff states _ (joint (initial .unit) (u .unit))).mp h.1.2.1
  have table (i j : Point) : initial .unit i = false → initial .unit j = false →
      initial .unit (states.operation .unit i) = initial .unit (states.operation .unit j) →
      two .unit i = two .unit j → i = j := by
    cases i <;> cases j <;> decide
  exact table x y hx hy ((joint_iff _ _ _ _).mp (stable .unit hxy)).1
    ((agreement_iff false .unit x y).mp (h.separates.2 .unit hxy))

/-- Example 17.12, the three occurrences over zero give a cardinal lower
bound for any sound attribute, with no finiteness assumption on its type. -/
theorem three_le_of_sound {U : PUnit.{1} → Type*} {u : ∀ s, Point → U s}
    (h : (records false).vocabulary.SoundProduct (records false).system initial u) :
    3 ≤ #(U .unit) := by
  let f := fun i : Fin 3 => if i = 0 then a else if i = 1 then b else d
  have hf : ∀ i, initial .unit (f i) = false ∧ three .unit (f i) = i := by
    unfold f
    decide
  have hi : Function.Injective (u .unit ∘ f) := by
    intro i j e
    have he := injective_on_zero h (hf i).1 (hf j).1 e
    exact (hf i).2.symm.trans ((congrArg (three .unit) he).trans (hf j).2)
  simpa using lift_mk_le_lift_mk_of_injective hi

/-- Example 17.12, the prescribed attribute (0,1,0,2) attains the sound
minimum on the table without requests. -/
theorem sound_minimum_three :
    IsLeast {κ : Cardinal.{0} | ∃ (U : PUnit.{1} → Type) (u : ∀ s, Point → U s),
      (records false).vocabulary.SoundProduct (records false).system initial u ∧
        #(U .unit) = κ} 3 := by
  refine ⟨⟨fun _ => Fin 3, three, sound, by simp⟩, ?_⟩
  rintro _ ⟨U, u, h, rfl⟩
  exact three_le_of_sound h

/-- Example 17.12, the added request passes the hypothesis of Theorem 17.10. -/
theorem request_le_intersection :
    (records true).system.Extends
      (fun s => Setoid.ker (initial s) ⊓ (records true).vocabulary.agreement s) := by
  rintro s _ _ ⟨_, rfl, rfl⟩
  exact ⟨rfl, (agreement_iff true s a b).mpr rfl⟩

/-- Example 17.12, applying the operation to the requested pair forces a and c
into the same class of the least functional closure. -/
theorem closure_a_c : ((records true).system.closure .unit).r a c := by
  have h := (Unary.functional_iff states _ ((records true).system.closure .unit)).mp
    (records true).system.closure_functional
  exact h .unit (x := a) (y := b)
    ((records true).system.closure_extends .unit a b ⟨rfl, rfl, rfl⟩)

/-- Example 17.12, the forced pair disagrees on the initial reading, ruling
out every sound identification preserving it after adding the request. -/
theorem no_sound_preserving_initial :
    ¬ ∃ θ, (records true).vocabulary.Sound (records true).system θ ∧
      θ ≤ fun s => Setoid.ker (initial s) := by
  rintro ⟨θ, h, hp⟩
  exact Bool.false_ne_true (hp .unit ((h.bounds .unit a c).1 closure_a_c))

end SHIGURE.Occurrence.FourOccurrences
