import Formal.SHIGURE.Part3.SemanticChanges.CopyingSharedPrimitivePreservation

/-! # A shared observation and partial quantity under state collapse

The two-sort model tests literal sharing of the value sort and preservation of the full domain.
-/

noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory
open AlgebraicGeometry CategoryTheory SHIGURE.Copying

namespace SharedOutputExamples
open Opposite

/-- A real partial quantity and observation share the value sort, not the state sort. -/
private def signature : Signature.{0} where
  SortType := Bool
  Total := Empty
  Rel := Empty
  Partial := Unit
  Quantity := Unit
  totalArity e := nomatch e
  relInputs e := nomatch e
  partialArity _ := ⟨[false], true⟩
  quantityArity _ := ⟨[false], true⟩

/-- Both declarations have actual native interpretations with a full partial domain. -/
private def native : Structure signature where
  carrier _ := Bool
  total e := nomatch e
  relation e := nomatch e
  partialDomain _ := Set.univ
  partialValue _ _ := false
  quantity _ _ := false

/-- Independent model validity precedes the choice of a state map. -/
private def theory : Theory.{0} := ⟨signature, Empty, fun e => nomatch e⟩

/-- A noninjective state map fixes every value and preserves both declarations. -/
private def collapse : StructureMap native native where
  onSort := fun (s : Bool) => match s with
    | false => fun _ => false
    | true => id
  total_comm e := nomatch e
  relation_mem e := nomatch e
  partial_mem _ _ _ := Set.mem_univ _
  partial_comm _ _ := rfl
  quantity_comm _ _ := rfl

/-- The fixed vocabulary contains exactly the shared value carrier. -/
private def valueSignature : Signature.{0} where
  SortType := PUnit
  Total := Empty
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity e := nomatch e
  relInputs e := nomatch e
  partialArity e := nomatch e
  quantityArity e := nomatch e

/-- The single shared carrier is literally the native value carrier. -/
private def namesAt (s : Bool) : Subsignature valueSignature signature :=
  ⟨{ onSort := fun _ => s
     onTotal := fun e => nomatch e
     onRel := fun e => nomatch e
     onPartial := fun e => nomatch e
     onQuantity := fun e => nomatch e
     totalArity := fun e => nomatch e
     relInputs := fun e => nomatch e
     partialArity := fun e => nomatch e
     quantityArity := fun e => nomatch e },
    ⟨(fun (a b : PUnit) _ => by cases a; cases b; rfl),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a),
      (fun (a _b : Empty) _ => Empty.elim a)⟩⟩

/-- Fix the value carrier rather than the independent state carrier. -/
private def names := namesAt true

/-- Identity interpretation satisfies the primitive shared-syntax condition. -/
theorem identity_literal_shared_syntax :
    LiteralSharedSyntax (Interpretation.identity theory) names names where
  sorts := rfl
  operation e := nomatch e
  relation e := nomatch e
  partialDomain e := nomatch e

/-- Endpoint validity cannot compensate for a wrong shared sort declaration. -/
theorem wrong_shared_sort_not_literal :
    ¬ LiteralSharedSyntax (Interpretation.identity theory) names (namesAt false) := by
  intro h
  have bad := congrFun h.sorts PUnit.unit
  change true = false at bad
  cases bad

/-- Use the actual nonempty integer affine scheme for the native sheaf realization. -/
private abbrev base := Spec (CommRingCat.of ℤ)

/-- The endpoint is an actual lawful, locally split copying model. -/
private def endpoint : Models theory base :=
  (constantCopyingModelFunctor theory ℤ).obj ⟨native, fun e => nomatch e⟩

/-- The prescribed fixed data is the actual full native reduct. -/
private def data := restrictDeclarations names.val endpoint.obj

/-- Construction 7.5 copying fixture. The endpoint's shared reduct is definitionally the prescribed
datum, allowing collapse on the variable sort. -/
private def fixed : FixedCopyingModel (S := theory) names data := ⟨endpoint, rfl⟩

/-- The arbitrary native state collapse is an actual fixed-category arrow. -/
private def arrow : FixedCopyingModel.Hom fixed fixed :=
  FixedCopyingModel.Hom.mk (ObjectProperty.homMk (constantStructureMap base collapse))
    (by
      intro k
      change constantCarrierMap base (id : Bool → Bool) = eqToHom _
      rfl)

/-- A genuine native observation and partial quantity retain their shared
values under a state collapse, using the same fixed native arrow. -/
theorem copying_shared_observation_and_partial_quantity :
    endpoint.obj.quantity () =
      sheafTupleMap arrow.modelHom.hom.onSort [false] ≫ endpoint.obj.quantity () ∧
    endpoint.obj.partialValue () =
      SheafPredicate.mapAlong (sheafTupleMap arrow.modelHom.hom.onSort [false])
        (arrow.modelHom.hom.preservesDomain ()) ≫ endpoint.obj.partialValue () := by
  have hq := arrow.quantity_observation () PUnit.unit rfl
  have hp := arrow.partial_quantity_value () PUnit.unit rfl
  change endpoint.obj.quantity () ≫ 𝟙 _ = _ at hq
  change endpoint.obj.partialValue () ≫ 𝟙 _ = _ at hp
  rw [CategoryTheory.Category.comp_id] at hq hp
  exact ⟨hq, hp⟩

/-- The same partial quantity has its whole forward domain condition as well. -/
theorem copying_shared_partial_quantity_domain :
    (endpoint.obj.partialDomain ()).carrier ≤
      ((endpoint.obj.partialDomain ()).preimage
        (sheafTupleMap arrow.modelHom.hom.onSort [false])).carrier :=
  arrow.partial_quantity_domain ()

end SharedOutputExamples
end SHIGURE.SemanticChanges.CopyingTheory
