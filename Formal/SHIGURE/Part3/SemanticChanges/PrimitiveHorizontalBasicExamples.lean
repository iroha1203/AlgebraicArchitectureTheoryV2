import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalChanges
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveCarrierExamples

/-! # Three independent theories and a genuinely retyped horizontal composite

The intermediate map has different components at its two sorts. The example
therefore distinguishes the correct translated middle component from the other
component, while the first change and the composite remain noninjective.
-/

namespace SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples

open PrimitiveCarrierExamples

/-- Bare vocabularies support every specified sort translation. -/
def sortInterpretation {X Y : Type} (f : X → Y) : Interpretation (theory X) (theory Y) where
  onSort := f
  translation :=
    { operation := fun op => match op with
        | .total x => nomatch x
        | .partialOp x => nomatch x
        | .quantity x => nomatch x
      relation := fun r => nomatch r
      partialDomain := fun p => nomatch p }
  total x := nomatch x
  quantity x := nomatch x
  partialDefined x := nomatch x
  definedPartial x := nomatch x
  preserves x := nomatch x

/-- Each sort has an independent Boolean carrier in this actual Part I model. -/
def boolModel (X : Type) : Model (theory X) :=
  ⟨{ carrier := fun _ => Bool
     total f := nomatch f
     relation r := nomatch r
     partialDomain p := nomatch p
     partialValue p := nomatch p
     quantity q := nomatch q }, fun name => nomatch name⟩

/-- The first theory translation selects the true middle sort. -/
def firstInterpretation : Interpretation (theory Unit) (theory Bool) :=
  sortInterpretation (fun _ => true)

/-- The second translation takes the middle sorts to different target sorts. -/
def secondInterpretation : Interpretation (theory Bool) (theory (Fin 3)) :=
  sortInterpretation (fun b => if b then 2 else 0)

/-- A noninjective first change is supplied as raw primitive data. -/
def firstChange : PrimitiveModelMap firstInterpretation (boolModel Unit) (boolModel Bool) :=
  ⟨fun _ _ => false, {
    total := fun f => nomatch f
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p
    partialValue := fun p => nomatch p
    quantity := fun q => nomatch q }⟩

/-- The two middle components are distinct, before any semantic composite is formed. -/
def secondChange : PrimitiveModelMap secondInterpretation
    (boolModel Bool) (boolModel (Fin 3)) :=
  ⟨fun s x => match (s : Bool) with | true => !x | false => x, {
    total := fun f => nomatch f
    relation := fun r => nomatch r
    partialDomain := fun p => nomatch p
    partialValue := fun p => nomatch p
    quantity := fun q => nomatch q }⟩

/-- The composite actually uses the component at the translated middle sort. -/
theorem horizontal_uses_translated_sort :
    (primitiveHorizontal firstChange secondChange).onSort () false = true := rfl

/-- Replacing the translated middle sort by the other component changes the result. -/
theorem wrong_middle_component_fails :
    (primitiveHorizontal firstChange secondChange).onSort () false ≠
      secondChange.onSort false (firstChange.onSort () false) := by
  intro h
  exact Bool.false_ne_true h.symm

/-- Noninjectivity is permitted by the raw construction and the actual model arrow. -/
theorem horizontal_not_injective :
    ¬ Function.Injective ((primitiveHorizontal firstChange secondChange).onSort ()) := by
  intro h
  exact Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)

end SHIGURE.SemanticChanges.PrimitiveHorizontalBasicExamples
