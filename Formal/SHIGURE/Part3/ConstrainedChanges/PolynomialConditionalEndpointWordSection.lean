import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRestrictedWordRecords
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalFiber

/-! # A presentation of each supported solution

## Implementation notes

The projection is an equivalence even after imposing an arbitrary
condition on the value of the fixed record. A chosen section lifts
individual comparisons without changing the record.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Groupoid A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) {F : C ⥤ M} {a : M} (S : A ⥤ EndpointFiber F a)

local notation "records" => (S ⋙ CategoricalPullback.π₁ _ _)
local notation "words" => CategoricalPullback e.functor records
local notation "forgetW" => CategoricalPullback.π₂ e.functor records

/-- Corollary 8.9. Choose a presentation over each original
record, leaving that entire record unchanged. -/
def endpointWordSection : A ⥤ words where
  obj x := ⟨e.inverse.obj ((records).obj x), x, e.counitIso.app _⟩
  map f := ⟨e.inverse.map ((records).map f), f, e.counitIso.hom.naturality ((records).map f)⟩
  map_id x := CategoricalPullback.hom_ext (by simp) rfl
  map_comp f g := CategoricalPullback.hom_ext (by simp) rfl

/-- The comparison of underlying supported solutions in (8.1)
forgets only the word presentation. -/
def endpointWordSolutions {Z : Type*} (ev : EndpointFiber F a ⥤ Discrete Z) (V : Set Z) :
    EvaluatedFiber (forgetW ⋙ S ⋙ ev) V ≌ EvaluatedFiber (S ⋙ ev) V := by
  letI := endpointWordProjection e S
  exact evaluatedPresentation (forgetW).asEquivalence (S ⋙ ev) V

end SHIGURE.ConstrainedChanges
