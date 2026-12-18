import Formal.SHIGURE.Part6.OccurrenceIdentity.GraphReadings
import Formal.SHIGURE.Part6.OccurrenceIdentity.NoGreatest

/-! # Domain readings and strict substitution in Setting 17.5

## Implementation notes

Chapter 1 stores a separate domain only for a partial operation. For a
literal list of all domain readings, the total and quantity domains can
be included as a single constant truth reading on each input sort. The
ordinary partial-domain readings require no such addition. On the
signature of Example 17.7 we also test the distinction between a false
answer and undefined evaluation.
-/

namespace SHIGURE.Occurrence

universe u
variable {σ : Signature.{u}} {A : Structure σ}

namespace Complete

/-- Include the constant reading of membership in a total domain. -/
def withTotalDomains (D : Complete A) : Complete A :=
  { D with extra := fun s Z f => D.extra s Z f ∨
      (⟨Z, f⟩ : Σ T : Type u, A.carrier s → Part T) = ⟨_, fun _ => truth.{u} True⟩ }

/-- Each coordinate of each actual operation domain is a basic reading. -/
theorem generated_domain (D : Complete A) (e : Operation σ) {s}
    (k : Hole A.carrier e.arity.inputs s) :
    Generated D.withTotalDomains s _ (fun x => truth.{u} (A.applyOp e (k.fill x)).Dom) := by
  cases e with
  | total _ | quantity _ => exact .extra (.inr rfl)
  | partialOp p => exact .domain p k

/-- The full domain of a total symbol descends to the full product, even
if one of its input sorts is empty. -/
theorem total_pullback (θ : ∀ s, Setoid (A.carrier s)) (t : σ.Total) :
    {x | (A.applyOp (.total t) x).Dom} = project θ ⁻¹' Set.univ := rfl

end Complete

namespace NoGreatest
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

end NoGreatest
end SHIGURE.Occurrence
