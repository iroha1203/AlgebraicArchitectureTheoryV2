import Formal.SHIGURE.Part3.SemanticChanges.NativeStagePrograms

/-!
# Native evaluation on the actual input of the source declaration

The source of an interpretation uses its own ordered assignments. Mapping
their sorts gives the target assignment on which to read the written
replacement. The pullback theorems of Part I then identify all generalized
inputs and all generalized outputs with the actual pulled-back model.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm

variable {S T : Theory.{u}} (i : Interpretation S T) (B : Model T) {Z : Type u}

/-- The actual assignment of a source profile with its sorts translated. -/
def translatedInput (Γ : List S.signature.SortType) :
    Assignment (B.obj.carrier ∘ i.onSort) Γ ⟶ Assignment B.obj.carrier (Γ.map i.onSort) :=
  ↾fun a => a.mapSorts i.onSort

/-- Evaluation on a family in the actual source input for any primitive,
including its full partial domain and the prescribed value on that domain. -/
theorem translatedPrimitive_iff (op : Operation S.signature)
    (x : Z ⟶ Assignment (B.obj.carrier ∘ i.onSort) op.arity.inputs)
    (y : Z ⟶ B.obj.carrier (i.onSort op.arity.output)) :
    (termStages B (i.translation.operation op)).holds (x ≫ translatedInput i B _) y ↔
      (termStages (i.pullbackModel B) (.primitive op)).holds x y := by
  constructor
  · intro h z
    exact (Term.primitive_evaluates_iff _ op _ _).2
      ((i.pullback_graph_iff B.obj B.property op (x z) (y z)).2 (h z))
  · intro h z
    exact (i.pullback_graph_iff B.obj B.property op (x z) (y z)).1
      ((Term.primitive_evaluates_iff _ op _ _).1 (h z))

/-- On the actual source assignments the translated partial term has
exactly the native pullback's displayed graph, at every Set stage. -/
theorem translatedPartial_graph_iff (p : S.signature.Partial)
    (x : Z ⟶ Assignment (B.obj.carrier ∘ i.onSort) (S.signature.partialArity p).inputs)
    (y : Z ⟶ B.obj.carrier (i.onSort (S.signature.partialArity p).output)) :
    (termStages B (i.translation.operation (.partialOp p))).holds (x ≫ translatedInput i B _) y ↔
      StageGraph ((rule S).domain (i.pullbackModel B) p) ((rule S).partialValue (i.pullbackModel B) p) x y :=
  (translatedPrimitive_iff i B (.partialOp p) x y).trans (namedPartial_stageGraph_iff (i.pullbackModel B) p x y)

/-- On the actual source input the translated relation is the pullback
model's relation, evaluated at each member of the input family. -/
theorem translatedRelation_iff (r : S.signature.Rel)
    (x : Z ⟶ Assignment (B.obj.carrier ∘ i.onSort) (S.signature.relInputs r)) :
    predicateStages B (i.translation.relation r) (x ≫ translatedInput i B _) ↔
      ∀ z, x z ∈ (i.pullbackModel B).obj.relation r :=
  ⟨fun h z => (i.pullback_relation_iff B.obj B.property r _).2 (h z),
    fun h z => (i.pullback_relation_iff B.obj B.property r _).1 (h z)⟩

/-- The specified translated guard on the source input family is precisely
the pullback model's actual domain. -/
theorem translatedDomain_iff (p : S.signature.Partial)
    (x : Z ⟶ Assignment (B.obj.carrier ∘ i.onSort) (S.signature.partialArity p).inputs) :
    predicateStages B (i.translation.partialDomain p) (x ≫ translatedInput i B _) ↔
      ∀ z, x z ∈ (i.pullbackModel B).obj.partialDomain p :=
  ⟨fun h z => (i.pullback_partialDomain_iff B.obj B.property p _).2 (h z),
    fun h z => (i.pullback_partialDomain_iff B.obj B.property p _).1 (h z)⟩

end SHIGURE.SemanticChanges.NativeCartesian
