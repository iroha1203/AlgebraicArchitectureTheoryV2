import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps

/-! # Empty and arbitrary carriers under a genuine sort change

Construction 7.5 permits arbitrary set maps, including maps with empty
domain. These bare signatures isolate that claim and use different source
and target sort types. The interpretation selects the first target sort;
the other target sort is independent of the source carrier.
-/

namespace SHIGURE.SemanticChanges.PrimitiveCarrierExamples

open CategoryTheory

/-- A bare vocabulary on a specified small set of sorts. -/
def signature (Sorts : Type) : Signature.{0} where
  SortType := Sorts
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity f := nomatch f
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- The empty family of required Laws places no inhabitation condition on any sort. -/
def theory (Sorts : Type) : Theory.{0} :=
  ⟨signature Sorts, Empty, fun name => nomatch name⟩

/-- Interpret the single source sort by the first of two target sorts. -/
def interpretation : Interpretation (theory Unit) (theory Bool) where
  onSort _ := false
  translation :=
    { operation := fun op => match op with
        | .total f => nomatch f
        | .partialOp p => nomatch p
        | .quantity q => nomatch q
      relation := fun r => nomatch r
      partialDomain := fun p => nomatch p }
  total f := nomatch f
  quantity q := nomatch q
  partialDefined p := nomatch p
  definedPartial p := nomatch p
  preserves name := nomatch name

/-- The source can have any specified carrier, including the empty set. -/
def source (X : Type) : Model (theory Unit) :=
  ⟨{ carrier _ := X
     total f := nomatch f
     relation r := nomatch r
     partialDomain p := nomatch p
     partialValue p := nomatch p
     quantity q := nomatch q }, fun name => nomatch name⟩

/-- The target has the independently specified carrier at false and a singleton at true. -/
def target (Y : Type) : Model (theory Bool) :=
  ⟨{ carrier := fun | false => Y | true => Unit
     total f := nomatch f
     relation r := nomatch r
     partialDomain p := nomatch p
     partialValue p := nomatch p
     quantity q := nomatch q }, fun name => nomatch name⟩

/-- Every set function between the selected carriers satisfies the raw primitive equations. -/
theorem any_function_preserves {X Y : Type} (f : X → Y) :
    PrimitivePreserves interpretation (source X) (target Y) (fun _ => f) where
  total op := nomatch op
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- Empty-to-empty maps satisfy the same predicate as arbitrary functions. -/
noncomputable def emptyArrow : source Empty ⟶ interpretation.pullback.obj (target Empty) :=
  (any_function_preserves (fun x => nomatch x)).toModelHom

/-- Construction 7.5 carrier test. Choosing the empty type at the sole source sort exercises
preservation equations with no source inputs. -/
theorem empty_source : IsEmpty ((source Empty).obj.carrier ()) :=
  ⟨fun x => nomatch x⟩

/-- Its selected target carrier is empty as well, while the other sort remains inhabited. -/
theorem independent_target_sorts :
    IsEmpty ((target Empty).obj.carrier false) ∧ Nonempty ((target Empty).obj.carrier true) :=
  ⟨⟨fun x => nomatch x⟩, ⟨()⟩⟩

/-- The raw data correctly excludes a function from a singleton to an empty carrier. -/
theorem no_raw_map_to_empty :
    IsEmpty (PrimitiveModelMap interpretation (source Unit) (target Empty)) :=
  ⟨fun comparison => nomatch comparison.onSort () ()⟩

/-- The same exclusion holds for the entire actual model Hom set by the proved equivalence. -/
theorem no_model_arrow_to_empty :
    IsEmpty (source Unit ⟶ interpretation.pullback.obj (target Empty)) :=
  ⟨fun h => no_raw_map_to_empty.false (PrimitiveModelMap.ofModelHom h)⟩

end SHIGURE.SemanticChanges.PrimitiveCarrierExamples
