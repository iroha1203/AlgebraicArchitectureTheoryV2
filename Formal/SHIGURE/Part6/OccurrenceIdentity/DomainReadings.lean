import Formal.SHIGURE.Part6.OccurrenceIdentity.CompleteRecords

/-! # Domain readings in Setting 17.5

## Implementation notes

Chapter 1 stores a separate domain only for a partial operation. For a
literal list of all domain readings, the total and quantity domains can
be included as a single constant truth reading on each input sort. The
ordinary partial-domain readings require no such addition.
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

end SHIGURE.Occurrence
