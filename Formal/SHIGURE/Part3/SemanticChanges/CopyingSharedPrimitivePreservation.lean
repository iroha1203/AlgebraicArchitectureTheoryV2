import Formal.SHIGURE.Part3.SemanticChanges.CopyingFixedPrimitiveMaps
import Formal.SHIGURE.Part1.NameOnlyInterpretations

/-! # Literal shared primitive syntax and shared-output preservation

The shared syntax data consists only of sort and primitive replacement
identities. Interpretation equivalence is derived from those components.
Quantities into shared value carriers express observations, and partial
operations into such carriers retain both their domains and partial values.
-/

universe u
noncomputable section
namespace SHIGURE.SemanticChanges.CopyingTheory
open AlgebraicGeometry CategoryTheory SHIGURE.Copying
variable {S T : Theory.{u}} {K : Signature.{u}} {X : Scheme.{u}}

/-- A shared vocabulary is preserved literally on every primitive replacement,
rather than through an assumed model comparison or equivalence. -/
structure LiteralSharedSyntax (i : Interpretation S T)
    (left : Subsignature K S.signature) (right : Subsignature K T.signature) : Prop where
  /-- Both inclusions name literally the same translated shared sorts. -/
  sorts : i.onSort ∘ left.val.onSort = right.val.onSort
  /-- Each shared operation replacement is the named target primitive term. -/
  operation (o : Operation K) :
    HEq ((i.translation.comp left.val.toTranslation).operation o)
      (right.val.toTranslation.operation o)
  /-- Each shared relation replacement is the named target predicate. -/
  relation (r : K.Rel) :
    HEq ((i.translation.comp left.val.toTranslation).relation r)
      (right.val.toTranslation.relation r)
  /-- Each shared partial-domain replacement is the named target domain formula. -/
  partialDomain (p : K.Partial) :
    HEq ((i.translation.comp left.val.toTranslation).partialDomain p)
      (right.val.toTranslation.partialDomain p)

/-- Primitive component identities reconstruct the entire dependent translation. -/
private theorem translation_eq_of_components {L : Signature.{u}}
    {f g : K.SortType → L.SortType} (sorts : f = g)
    (a : Translation K L f) (b : Translation K L g)
    (operations : ∀ o, HEq (a.operation o) (b.operation o))
    (relations : ∀ r, HEq (a.relation r) (b.relation r))
    (domains : ∀ p, HEq (a.partialDomain p) (b.partialDomain p)) :
    (sorts ▸ a) = b := by
  cases sorts
  rcases a with ⟨ao, ar, ad⟩
  rcases b with ⟨bo, br, bd⟩
  have ho : ao = bo := funext fun o => eq_of_heq (operations o)
  have hr : ar = br := funext fun r => eq_of_heq (relations r)
  have hd : ad = bd := funext fun p => eq_of_heq (domains p)
  cases ho
  cases hr
  cases hd
  rfl

/-- Interpretation equivalence is proved from the literal primitive syntax;
it is not an input to the shared-data construction. -/
theorem LiteralSharedSyntax.interpretations_equivalent
    {i : Interpretation S T} {left : Subsignature K S.signature}
    {right : Subsignature K T.signature} (h : LiteralSharedSyntax i left right) :
    (i.comp (left.val.toInterpretation (T := S))).Equivalent
      (right.val.toInterpretation (T := T)) := by
  apply Interpretation.Equivalent.of_translation h.sorts
  have eq := translation_eq_of_components h.sorts
    (i.translation.comp left.val.toTranslation) right.val.toTranslation
    h.operation h.relation h.partialDomain
  change Translation.Equivalent (S := K.emptyTheory) (T := T)
    (h.sorts ▸ (i.translation.comp left.val.toTranslation)) right.val.toTranslation
  rw [eq]
  exact Translation.Equivalent.refl (S := K.emptyTheory) (T := T) _

/-- Literal shared primitive syntax forces equality of the complete native
shared reduct, including the domain and value of every partial declaration. -/
theorem LiteralSharedSyntax.reduct_equality
    {i : Interpretation S T} {left : Subsignature K S.signature}
    {right : Subsignature K T.signature} (h : LiteralSharedSyntax i left right)
    (B : Models T X) :
    restrictDeclarations left.val ((pullback i X).obj B).obj =
      restrictDeclarations right.val B.obj := by
  calc
    _ = ((pullback (left.val.toInterpretation (T := S)) X).obj
        ((pullback i X).obj B)).obj :=
      (named_pullback_reduct left.val ((pullback i X).obj B)).symm
    _ = ((pullback (i.comp (left.val.toInterpretation (T := S))) X).obj B).obj :=
      congrArg (fun F : Models T X ⥤ Models K.emptyTheory X => (F.obj B).obj)
        (pullback_composition (left.val.toInterpretation (T := S)) i)
    _ = ((pullback (right.val.toInterpretation (T := T)) X).obj B).obj :=
      congrArg (fun F : Models T X ⥤ Models K.emptyTheory X => (F.obj B).obj)
        (pullback_equivalent _ _ h.interpretations_equivalent)
    _ = _ := named_pullback_reduct right.val B

/-- The target fixed equality required by the raw/fixed-Hom correspondence
is generated from original fixed endpoint data and primitive syntax alone. -/
theorem LiteralSharedSyntax.fixed_pullback
    {i : Interpretation S T} {left : Subsignature K S.signature}
    {right : Subsignature K T.signature} (h : LiteralSharedSyntax i left right)
    {data : SheafStructure K (Scheme.zariskiTopology.over X)}
    (B : FixedCopyingModel right data) :
    restrictDeclarations left.val ((pullback i X).obj B.model).obj = data :=
  (h.reduct_equality B.model).trans B.fixed

/-- Transport an actual fixed endpoint without selecting a reduct isomorphism. -/
def LiteralSharedSyntax.fixedEndpoint
    {i : Interpretation S T} {left : Subsignature K S.signature}
    {right : Subsignature K T.signature} (h : LiteralSharedSyntax i left right)
    {data : SheafStructure K (Scheme.zariskiTopology.over X)}
    (B : FixedCopyingModel right data) : FixedCopyingModel left data :=
  ⟨(pullback i X).obj B.model, h.fixed_pullback B⟩

namespace FixedCopyingModel
variable {names : Subsignature K S.signature}
  {data : SheafStructure K (Scheme.zariskiTopology.over X)}

/-- The equality-induced shared identity at an output named by the vocabulary. -/
theorem carrierEqAt (A B : FixedCopyingModel names data) {s : S.signature.SortType}
    (k : K.SortType) (output : s = names.val.onSort k) :
    A.model.obj.carrier s = B.model.obj.carrier s :=
  (congrArg A.model.obj.carrier output).trans
    ((A.carrier_eq k).trans
      ((B.carrier_eq k).symm.trans (congrArg B.model.obj.carrier output).symm))

/-- A fixed native arrow is the transported identity at every shared output. -/
theorem Hom.shared_output {A B : FixedCopyingModel names data} (f : Hom A B)
    {s : S.signature.SortType} (k : K.SortType) (output : s = names.val.onSort k) :
    f.modelHom.hom.onSort s = eqToHom (carrierEqAt A B k output) := by
  cases output
  exact f.fixes k

/-- Observations are quantities into shared value carriers: their preservation
is the native quantity square with the output component fixed. -/
theorem Hom.quantity_observation {A B : FixedCopyingModel names data} (f : Hom A B)
    (q : S.signature.Quantity) (k : K.SortType)
    (output : (S.signature.quantityArity q).output = names.val.onSort k) :
    A.model.obj.quantity q ≫ eqToHom (carrierEqAt A B k output) =
      sheafTupleMap f.modelHom.hom.onSort (S.signature.quantityArity q).inputs ≫
        B.model.obj.quantity q := by
  rw [← f.shared_output k output]
  exact f.modelHom.hom.preservesQuantity q

/-- A partial quantity retains its entire forward domain condition. -/
theorem Hom.partial_quantity_domain {A B : FixedCopyingModel names data} (f : Hom A B)
    (p : S.signature.Partial) :
    (A.model.obj.partialDomain p).carrier ≤
      ((B.model.obj.partialDomain p).preimage
        (sheafTupleMap f.modelHom.hom.onSort (S.signature.partialArity p).inputs)).carrier :=
  f.modelHom.hom.preservesDomain p

/-- Partial quantities into shared value carriers preserve their values on the
source domain, in addition to the separately retained forward domain condition. -/
theorem Hom.partial_quantity_value {A B : FixedCopyingModel names data} (f : Hom A B)
    (p : S.signature.Partial) (k : K.SortType)
    (output : (S.signature.partialArity p).output = names.val.onSort k) :
    A.model.obj.partialValue p ≫ eqToHom (carrierEqAt A B k output) =
      SheafPredicate.mapAlong
        (sheafTupleMap f.modelHom.hom.onSort (S.signature.partialArity p).inputs)
        (f.modelHom.hom.preservesDomain p) ≫ B.model.obj.partialValue p := by
  rw [← f.shared_output k output]
  exact f.modelHom.hom.preservesPartial p

end FixedCopyingModel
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

/-- The endpoint has a literal fixed reduct. -/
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
