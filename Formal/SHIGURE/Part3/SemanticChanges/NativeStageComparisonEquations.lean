import Formal.SHIGURE.Part3.SemanticChanges.NativeSelectedOriginalPrograms
import Formal.SHIGURE.Part3.SemanticChanges.OriginalStageEquations
import Formal.SHIGURE.Part3.SemanticChanges.SetComparisonInterpretation

/-!
# Pointwise comparison equations in the native original algebra

The generalized equations on native assignments give the Part I graph
preservation formula on the same component functions. The partial clause
uses exactly the actual domain element. When those components have the
prescribed values on the fixed sorts, the observation clause follows on
the same functions and no change of endpoints is involved.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

variable {S T : Theory.{u}} (i : Interpretation S T) (A : Model S) (B : Model T)
variable (H : SetComparisonValues i A B)

/-- The five stage calculations at the actual source arrows are the primitive
Set comparison equations of Construction 7.5, with the identical family of functions. -/
theorem nativeStageEquations_iff_setComparisonEquations :
    (nativeStageData B i).Equations (primitiveAt (rule S) A) (fun s => ↾(H s)) ↔
      SetComparisonEquations i A B H := by
  constructor
  · intro h
    refine ⟨?_, fun r xs hx => h.relation r ⟨xs,hx⟩, fun p xs hx => h.guard p ⟨xs,hx⟩⟩
    intro op xs y edge
    cases op with
    | total f =>
      obtain rfl := (A.obj.graph_total_iff f xs y).1 edge
      exact h.total f xs
    | quantity q =>
      obtain rfl := (A.obj.graph_quantity_iff q xs y).1 edge
      exact h.quantity q xs
    | partialOp p =>
      obtain ⟨hx, rfl⟩ := (A.obj.graph_partial_iff p xs y).1 edge
      exact h.partialValue p ⟨xs,hx⟩
  · rintro ⟨edges, rel, guard⟩
    exact {
      total := fun f xs => edges (.total f) xs _ ((A.obj.graph_total_iff f xs _).2 rfl)
      quantity := fun q xs => edges (.quantity q) xs _ ((A.obj.graph_quantity_iff q xs _).2 rfl)
      relation := fun r xs => rel r xs.val xs.property
      guard := fun p xs => guard p xs.val xs.property
      partialValue := fun p xs => edges (.partialOp p) xs.val _ ((A.obj.graph_partial_iff p xs.val _).2 ⟨xs.property,rfl⟩) }

/-- For prescribed fixed components the six native equations are the Set preservation
equations on those same functions, including at every interpreted coefficient model. -/
theorem nativeStageSixEquations_iff_setComparisonEquations {Name : Type*}
    (fixedSort : Name → S.signature.SortType)
    (fixedValue : ∀ j, A.obj.carrier (fixedSort j) ⟶ B.obj.carrier (i.onSort (fixedSort j)))
    (fixed : ∀ j, (↾(H (fixedSort j))) = fixedValue j) :
    (nativeStageData B i).SixEquations (primitiveAt (rule S) A) (fun s => ↾(H s)) fixedSort fixedValue ↔
      SetComparisonEquations i A B H := by
  constructor
  · intro h
    exact (nativeStageEquations_iff_setComparisonEquations i A B H).1 h.1
  · intro h
    have equations := (nativeStageEquations_iff_setComparisonEquations i A B H).2 h
    refine ⟨equations, ?_⟩
    intro op j e
    have transport {s t : S.signature.SortType} (h : s = t) :
        (h ▸ (↾(H s) : A.obj.carrier s ⟶ B.obj.carrier (i.onSort s))) = ↾(H t) := by
      subst t
      rfl
    rw [← fixed j, transport e]
    exact equations.total op

end SHIGURE.SemanticChanges.NativeCartesian
