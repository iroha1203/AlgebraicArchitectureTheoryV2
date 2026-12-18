import Formal.SHIGURE.Part6.OccurrenceIdentity.UnarySpecialization
import Formal.SHIGURE.Part6.OccurrenceIdentity.ContextCongruence

/-! # The one-point quotient after Theorem 17.6

The two occurrences are `false` and `true`, with `false` representing the common
output. The constant observation is the natural number zero.
-/

namespace SHIGURE.Occurrence.Unary.OnePoint

open QuotientsSymmetry

/-- The two-state system in the first example after Theorem 17.6. -/
abbrev states : UnarySystem Unit ℕ where
  State := Bool
  operation _ _ := false
  observe _ := 0

/-- The example imposes no additional identifications. -/
abbrev records := data states (fun _ _ => False)

/-- In §17.2 every future observation takes the value zero. -/
theorem agreement_all (s) (x y : Bool) :
    (records.vocabulary.agreement s).r x y := by
  rw [agreement_eq]
  exact fun _ => rfl

/-- The given observation is basic, whereas reading the state itself is
excluded from the entire substitution closure in this example. -/
theorem reading_tests :
    Basic states ℕ (fun x => Part.some (states.observe x)) ∧
      ¬ Generated records PUnit.unit Bool Part.some ∧ ¬ Basic states Bool Part.some := by
  suffices hn : ¬ Generated records PUnit.unit Bool Part.some from
    ⟨.observe, hn, fun h => hn (.extra h)⟩
  intro h
  have he := (records.agreement_iff _ false true).mp (agreement_all _ false true) _ _ h
  exact Bool.false_ne_true (Part.some_injective he)

/-- The universal relation really satisfies Definition 17.4 for these graphs. -/
theorem sound :
    records.vocabulary.Sound records.system records.vocabulary.agreement :=
  (records.agreement_greatest fun s x y _ => agreement_all s x y).1

/-- The quotient of §17.2 has exactly one class, represented by the common output. -/
def quotientEquiv : Quotient (records.vocabulary.agreement PUnit.unit) ≃ Unit where
  toFun _ := ()
  invFun _ := Quotient.mk _ false
  left_inv z := Quotient.inductionOn z (fun x => Quotient.sound (agreement_all _ false x))
  right_inv _ := rfl

/-- Both states give the same class in the actual quotient of §17.2. -/
theorem one_point (x y : Bool) :
    Quotient.mk (records.vocabulary.agreement PUnit.unit) x = Quotient.mk _ y :=
  quotientEquiv.injective rfl

end SHIGURE.Occurrence.Unary.OnePoint
