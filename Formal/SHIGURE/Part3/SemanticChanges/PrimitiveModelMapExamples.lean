import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps

/-! # Primitive comparison witnesses in actual Part I models

The two sorts distinguish state and value variables. Ordinary operations
have two state arguments; the partial operation and quantity have a state
and a value argument. The interpretation replaces the relation by a
positive conjunction. The models at its endpoints choose their relations
and partial domains independently.

The examples exercise the raw equations before constructing arrows. They
include forward preservation without reflection, a noninjective arrow,
and failures of each primitive preservation clause. The final bare-sort
example permits an empty carrier.
-/

namespace SHIGURE.SemanticChanges.PrimitiveComparisonExamples

open CategoryTheory

/-- A two-sort vocabulary with all four Part I primitive symbol families. -/
def signature : Signature.{0} where
  SortType := Bool
  Total := Unit
  Rel := Unit
  Partial := Unit
  Quantity := Unit
  totalArity _ := ⟨[false, false], false⟩
  relInputs _ := [false, true]
  partialArity _ := ⟨[false, true], false⟩
  quantityArity _ := ⟨[false, true], true⟩

/-- Endpoint models may choose their data freely; there are no required Laws. -/
def theory : Theory.{0} := ⟨signature, Empty, fun name => nomatch name⟩

/-- A genuine positive-formula replacement of the source relation. -/
def translation : Translation signature signature id :=
  { Translation.identity signature with
    relation := fun r => ((Translation.identity signature).relation r).conj
      ((Translation.identity signature).relation r) }

/-- The actual interpretation proves operation totality and partial-domain equivalence
with the existing identity derivations, while using the new relation formula. -/
def interpretation : Interpretation theory theory where
  onSort := id
  translation := translation
  total := (Interpretation.identity theory).total
  quantity := (Interpretation.identity theory).quantity
  partialDefined := (Interpretation.identity theory).partialDefined
  definedPartial := (Interpretation.identity theory).definedPartial
  preserves name := nomatch name

/-- The relation and partial domain independently choose either all inputs or
only inputs whose first coordinate is false. -/
def realization (allRelations allDomains : Bool) : Structure signature where
  carrier _ := Bool
  total _ xs := xs.head
  relation _ := {xs | allRelations = true ∨ xs.head = false}
  partialDomain _ := {xs | allDomains = true ∨ xs.head = false}
  partialValue _ xs := xs.val.head
  quantity _ xs := xs.tail.head

/-- These are independent actual models, with their chosen relation and domain. -/
def model (allRelations allDomains : Bool) : Model theory :=
  ⟨realization allRelations allDomains, fun name => nomatch name⟩

/-- The equation helper evaluates the actual replacement AST on typed multivariable inputs. -/
theorem operation_evaluates_iff (M : Model theory) (op : Operation signature)
    (xs : Assignment M.obj.carrier op.arity.inputs) (y : M.obj.carrier op.arity.output) :
    (interpretation.translation.operation op).Evaluates M.obj
      (xs.mapSorts interpretation.onSort) y ↔ M.obj.Graph op xs y := by
  apply Term.evaluates_app_at op (fun i => .var (i.mapSorts id)) M.obj
    (xs.mapSorts id) xs ?_ y
  intro s i
  exact (Term.evaluates_var_iff _ _ _ _).2 (Assignment.mapSorts_apply id xs i)

/-- Reading an identity-retyped input tuple recovers every original coordinate. -/
private theorem pull_retyped {M : Model theory} {Γ : List signature.SortType}
    (xs : Assignment M.obj.carrier Γ) :
    (xs.mapSorts interpretation.onSort).pull (fun i => i.mapSorts id) = xs :=
  Assignment.ext fun {_} i => Assignment.mapSorts_apply id xs i

/-- The positive conjunction replacement has exactly the original relation's truth value. -/
theorem relation_holds_iff (M : Model theory) (r : signature.Rel)
    (xs : Assignment M.obj.carrier (signature.relInputs r)) :
    (interpretation.translation.relation r).Holds M.obj
      (xs.mapSorts interpretation.onSort) ↔ xs ∈ M.obj.relation r := by
  change (((xs.mapSorts interpretation.onSort).pull (fun i => i.mapSorts id)) ∈ M.obj.relation r ∧
    ((xs.mapSorts interpretation.onSort).pull (fun i => i.mapSorts id)) ∈ M.obj.relation r) ↔ _
  rw [pull_retyped]
  exact ⟨And.left, fun held => ⟨held, held⟩⟩

/-- The designated domain replacement keeps the original typed domain atom. -/
theorem domain_holds_iff (M : Model theory) (p : signature.Partial)
    (xs : Assignment M.obj.carrier (signature.partialArity p).inputs) :
    (interpretation.translation.partialDomain p).Holds M.obj
      (xs.mapSorts interpretation.onSort) ↔ xs ∈ M.obj.partialDomain p := by
  change ((xs.mapSorts interpretation.onSort).pull (fun i => i.mapSorts id)) ∈
    M.obj.partialDomain p ↔ _
  rw [pull_retyped]

/-- The identity functions from the restricted to the full model preserve all raw equations. -/
theorem restricted_to_full_preserves :
    PrimitivePreserves interpretation (model false false) (model true true) (fun _ x => x) where
  total f xs := (operation_evaluates_iff (model true true) (.total f) (xs.map (fun _ x => x)) _).2
    ((Structure.graph_total_iff _ _ _ _).2 rfl)
  relation r xs _ := (relation_holds_iff (model true true) r (xs.map (fun _ x => x))).2 (Or.inl rfl)
  partialDomain p xs _ := (domain_holds_iff (model true true) p (xs.map (fun _ x => x))).2 (Or.inl rfl)
  partialValue p xs := (operation_evaluates_iff (model true true) (.partialOp p) (xs.val.map (fun _ x => x)) _).2
    ((Structure.graph_partial_iff _ _ _ _).2 ⟨Or.inl rfl, rfl⟩)
  quantity q xs := (operation_evaluates_iff (model true true) (.quantity q) (xs.map (fun _ x => x)) _).2
    ((Structure.graph_quantity_iff _ _ _ _).2 rfl)

/-- The raw witness constructs an actual model arrow across the nonidentity relation translation. -/
noncomputable def restrictedToFull : model false false ⟶ interpretation.pullback.obj (model true true) :=
  restricted_to_full_preserves.toModelHom

/-- The two typed carrier functions are read back unchanged. -/
theorem restrictedToFull_apply (s : Bool) (x : Bool) :
    restrictedToFull.hom.onSort s x = x := rfl

/-- Construction 7.5 test assignment. Put the Boolean state before the value to test forward
preservation and failure of reflection on the same input. -/
def input (state value : Bool) : Assignment (realization false false).carrier [false, true] :=
  Assignment.cons state (Assignment.cons value Assignment.empty)

/-- The forward-preserving identity does not reflect partial definedness. -/
theorem domain_not_reflected :
    (interpretation.translation.partialDomain ()).Holds (model true true).obj
      (((input true false).map (fun _ x => x)).mapSorts interpretation.onSort) ∧
      input true false ∉ (model false false).obj.partialDomain () := by
  constructor
  · exact (domain_holds_iff _ () _).2 (Or.inl rfl)
  · rintro (impossible | impossible) <;> cases impossible

/-- The same model arrow need not reflect relation membership. -/
theorem relation_not_reflected :
    (interpretation.translation.relation ()).Holds (model true true).obj
      (((input true false).map (fun _ x => x)).mapSorts interpretation.onSort) ∧
      input true false ∉ (model false false).obj.relation () := by
  constructor
  · exact (relation_holds_iff _ () _).2 (Or.inl rfl)
  · rintro (impossible | impossible) <;> cases impossible

/-- Reversing only the independent domain choices makes the raw identity fail. -/
theorem full_to_restricted_domain_fails :
    ¬ PrimitivePreserves interpretation (model false true) (model false false) (fun _ x => x) := by
  intro preserves
  have held := (domain_holds_iff _ () _).1
    (preserves.partialDomain () (input true false) (Or.inl rfl))
  rcases held with impossible | impossible <;> cases impossible

/-- Reversing only the independent relation choices also makes the raw identity fail. -/
theorem full_to_restricted_relation_fails :
    ¬ PrimitivePreserves interpretation (model true false) (model false false) (fun _ x => x) := by
  intro preserves
  have held := (relation_holds_iff _ () _).1
    (preserves.relation () (input true false) (Or.inl rfl))
  rcases held with impossible | impossible <;> cases impossible

/-- All sort functions may collapse two states: the raw equations do not require injectivity. -/
theorem constant_preserves :
    PrimitivePreserves interpretation (model true true) (model false false) (fun _ _ => false) where
  total f xs := (operation_evaluates_iff (model false false) (.total f) (xs.map (fun _ _ => false)) _).2
    ((Structure.graph_total_iff _ _ _ _).2 rfl)
  relation r xs _ := (relation_holds_iff (model false false) r (xs.map (fun _ _ => false))).2 (Or.inr rfl)
  partialDomain p xs _ := (domain_holds_iff (model false false) p (xs.map (fun _ _ => false))).2 (Or.inr rfl)
  partialValue p xs := (operation_evaluates_iff (model false false) (.partialOp p) (xs.val.map (fun _ _ => false)) _).2
    ((Structure.graph_partial_iff _ _ _ _).2 ⟨Or.inr rfl, rfl⟩)
  quantity q xs := (operation_evaluates_iff (model false false) (.quantity q) (xs.map (fun _ _ => false)) _).2
    ((Structure.graph_quantity_iff _ _ _ _).2 rfl)

/-- A concrete noninjective actual model arrow is recovered from the primitive presentation. -/
theorem recovered_constant_not_injective :
    ¬ Function.Injective (constant_preserves.toModelHom.hom.onSort false) := by
  intro injective
  exact Bool.noConfusion (injective (a₁ := false) (a₂ := true) rfl)

/-- Alter just the ordinary operation, leaving all other endpoint data independent. -/
def changedTotal : Model theory :=
  ⟨{ realization true true with total := fun _ xs => !(xs.head) }, fun name => nomatch name⟩

/-- The ordinary-operation equation detects the changed output on a two-variable input. -/
theorem changed_total_fails :
    ¬ PrimitivePreserves interpretation (model true true) changedTotal (fun _ x => x) := by
  intro preserves
  let xs : Assignment (model true true).obj.carrier [false, false] :=
    Assignment.cons false (Assignment.cons true Assignment.empty)
  have graph := (operation_evaluates_iff _ (.total ()) _ _).1 (preserves.total () xs)
  have impossible := (Structure.graph_total_iff _ _ _ _).1 graph
  exact Bool.noConfusion impossible

/-- Construction 7.5 partial test. Negate the first argument while retaining the full domain to
isolate the independent value equation. -/
def changedPartial : Model theory :=
  ⟨{ realization true true with partialValue := fun _ xs => !(xs.val.head) }, fun name => nomatch name⟩

/-- Domain preservation alone does not imply preservation of the partial value. -/
theorem changed_partial_value_fails :
    ¬ PrimitivePreserves interpretation (model true true) changedPartial (fun _ x => x) := by
  intro preserves
  let xs : (model true true).obj.partialDomain () := ⟨input false true, Or.inl rfl⟩
  have graph := (operation_evaluates_iff _ (.partialOp ()) _ _).1 (preserves.partialValue () xs)
  have impossible := ((Structure.graph_partial_iff _ _ _ _).1 graph).2
  exact Bool.noConfusion impossible

/-- Alter just the quantity on its independently typed value output. -/
def changedQuantity : Model theory :=
  ⟨{ realization true true with quantity := fun _ xs => !(xs.tail.head) }, fun name => nomatch name⟩

/-- The quantity equation detects a changed value, using the second typed input coordinate. -/
theorem changed_quantity_fails :
    ¬ PrimitivePreserves interpretation (model true true) changedQuantity (fun _ x => x) := by
  intro preserves
  have graph := (operation_evaluates_iff _ (.quantity ()) _ _).1
    (preserves.quantity () (input true false))
  have impossible := (Structure.graph_quantity_iff _ _ _ _).1 graph
  exact Bool.noConfusion impossible

end SHIGURE.SemanticChanges.PrimitiveComparisonExamples
