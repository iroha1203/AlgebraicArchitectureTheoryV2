import Formal.SHIGURE.Part6.OccurrenceIdentity.QuotientEvaluation
import Formal.SHIGURE.Part6.OccurrenceIdentity.NoGreatest

/-! # Partial domains on the signature of Example 17.7

Unlike the original partial records, the structure below specifies the
whole domain. This lets us test strict evaluation and quantifier ranges.
-/

namespace SHIGURE.Occurrence.NoGreatest
open Point

/-- Complete the partial table by declaring that the operation is defined only at a. -/
abbrev actual : Structure partialSig where
  carrier := fun _ => Point
  total := fun t => nomatch t
  partialDomain := fun _ x => x.head = a
  partialValue := fun _ _ => a
  relation := fun r => nomatch r
  quantity := fun q => nomatch q

/-- The complete version of the first table of Example 17.7 retains no extra evaluations. -/
def completed : Complete actual where
  fixed := ∅
  quantity_fixed := fun q => nomatch q
  request := fun _ _ _ => False
  extra := fun _ _ _ => False

/-- The only designated subset is a nonempty proper domain. -/
theorem designated_tests :
    Designated actual [()] (actual.partialDomain ()) ∧ ¬ Designated actual [()] ∅ := by
  have nonempty : ∀ {Γ Q}, Designated actual Γ Q → Set.Nonempty Q := by
    intro Γ Q h
    cases h with
    | domain _ => exact ⟨.cons a .empty, rfl⟩
    | relation r => nomatch r
  exact ⟨.domain (), fun h => Set.not_nonempty_empty (nonempty h)⟩

/-- The primitive domain question at b answers false. Asking it after the
partial operation at b has no answer, even though its value at a exists. -/
theorem strict_reading :
    let k : Hole actual.carrier [()] () := .first .empty
    let f := fun x => truth.{0} (k.fill x ∈ actual.partialDomain ())
    let g := fun x => (actual.applyOp (.partialOp ()) (k.fill x)).bind f
    Generated completed () _ g ∧ f b = truth.{0} False ∧ (g a).Dom ∧ ¬ (g b).Dom := by
  intro k f g
  exact ⟨.substOp (.partialOp ()) k (.domain () k),
    (truth_eq_iff _ _).mpr (iff_of_false (by change b ≠ a; decide) id),
    ⟨rfl, trivial⟩, fun h => Point.noConfusion h.1⟩

/-- Adding all tests supplies equality and graph readings missing from this table. -/
theorem optional_tests :
    let F := { completed with extra := fun _ _ _ => True }
    F.EqRead () ∧ F.GraphRead (.partialOp ()) ∧
    ¬ completed.EqRead () ∧ ¬ completed.GraphRead (.partialOp ()) :=
  ⟨(completed.all_readings).1 (), (completed.all_readings).2 _,
    completed.not_eqRead_empty (s := ()) a,
    completed.not_graphRead_empty (.partialOp ()) (.cons a .empty)⟩

/-- The sentence saying that the designated range meets the domain. -/
def meetsDomain : Complete.Reading completed (fun _ => Unit)
    (Formula.ex (s := ()) (Γ := []) (.atom (.domain () (fun i => i)))) :=
  .ex () (.domain (D := completed) (Γ := [()]) () (fun i => i))

/-- The same existential test succeeds at a and fails at b. -/
theorem range_tests :
    meetsDomain.holdsIn actual (fun _ _ => {a}) .empty ∧
    ¬ meetsDomain.holdsIn actual (fun _ _ => {b}) .empty := by
  constructor
  · exact ⟨a, rfl, rfl⟩
  · rintro ⟨x, hx, he⟩
    have e : x = b := hx
    exact (show b ≠ a by decide) (e.symm.trans he)

/-- Image ranges cover the quotient range for every choice of allowed inputs.
In particular the two tests above still have different answers on the quotient. -/
theorem quotient_range (S : Set Point) :
    let θ := completed.vocabulary.agreement
    meetsDomain.holdsIn (quotientModel actual θ)
      (fun s _ => Quotient.mk (θ s) '' S) (project θ .empty) ↔
      meetsDomain.holdsIn actual (fun _ _ => S) .empty := by
  have hs : completed.vocabulary.Sound completed.system completed.vocabulary.agreement :=
    (completed.sound_iff _).mpr ⟨fun _ _ _ h => False.elim h,
      completed.agreement_functional, fun _ _ _ h => h⟩
  exact Complete.quotient_holdsIn_iff hs meetsDomain (fun _ _ => S) (fun s _ => Quotient.mk (completed.vocabulary.agreement s) '' S)
    (fun _ _ x hx => ⟨x, hx, rfl⟩) (fun _ _ _ hy => hy) .empty

end SHIGURE.Occurrence.NoGreatest
