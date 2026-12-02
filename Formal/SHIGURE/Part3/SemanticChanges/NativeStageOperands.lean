import Formal.SHIGURE.Part3.SemanticChanges.ActualPrimitivePredicates
import Formal.SHIGURE.Part3.SemanticChanges.NativeStagePrograms

/-!
# Reading argument families and strict binders in native models

At a Set stage the input of an operation is a family of Part I assignments.
The argument computations determine each of its coordinates. An application
then uses the actual named operation on precisely this family, including its
specified partial domain. A strict binder extends the original assignment by
its computed value before evaluating the body.
-/

open CategoryTheory

universe u

namespace SHIGURE.SemanticChanges.NativeCartesian

open ProgramTerm

variable {T : Theory.{u}} (B : Model T) {Γ Δ : List T.signature.SortType}
variable {s r : T.signature.SortType} {X Z : Type u}

/-- The native operand computation packs the child computations at their
original typed positions. It retains their common generalized domain. -/
def stageOperands (children : ∀ {a}, Var Δ a → StageValue X (B.obj.carrier a)) :
    StageValue X (Assignment B.obj.carrier Δ) where
  holds x v := ∀ {a} (i : Var Δ a), (children i).holds x (↾fun z => (v z) i)
  restrict h k _ i := (children i).restrict (h i) k
  functional h h' := by
    apply ConcreteCategory.hom_ext (C := Type u)
    intro z
    apply Assignment.ext
    intro a i
    exact ConcreteCategory.congr_hom (C := Type u) ((children i).functional (h i) (h' i)) z

/-- The actual native primitive graph is pointwise the Part I graph of that
symbol. The partial case uses a single lift for both the domain and value. -/
theorem actualOperation_iff (op : Operation T.signature)
    (x : Z ⟶ Assignment B.obj.carrier op.arity.inputs) (y : Z ⟶ B.obj.carrier op.arity.output) :
    ActualPrimitivePredicate.operation (r := rule T) B op x y ↔
      ∀ z, B.obj.Graph op (x z) (y z) := by
  cases op with
  | total f =>
    simp only [Structure.graph_total_iff]
    exact ⟨fun h z => ConcreteCategory.congr_hom (C := Type u) h z,
      fun h => ConcreteCategory.hom_ext (C := Type u) _ _ h⟩
  | quantity q =>
    simp only [Structure.graph_quantity_iff]
    exact ⟨fun h z => ConcreteCategory.congr_hom (C := Type u) h z,
      fun h => ConcreteCategory.hom_ext (C := Type u) _ _ h⟩
  | partialOp p =>
    constructor
    · intro h z
      exact (Term.primitive_evaluates_iff B.obj (.partialOp p) (x z) (y z)).1
        ((namedPartial_stageGraph_iff B p x y).2 h z)
    · intro h
      exact (namedPartial_stageGraph_iff B p x y).1 fun z =>
        (Term.primitive_evaluates_iff B.obj (.partialOp p) (x z) (y z)).2 (h z)

/-- The written application uses its own complete forest followed by the
same named operation. Its inputs can include genuinely partial child terms. -/
theorem app_stages_iff (op : Operation T.signature)
    (args : ∀ {a}, Var op.arity.inputs a → Term T.signature Γ a)
    (x : Z ⟶ Assignment B.obj.carrier Γ) (y : Z ⟶ B.obj.carrier op.arity.output) :
    (termStages B (.app op args)).holds x y ↔
      ∃ v, (stageOperands B (fun i => termStages B (args i))).holds x v ∧
        ActualPrimitivePredicate.operation (r := rule T) B op v y := by
  constructor
  · intro h
    have step (z : Z) := (Term.evaluates_app_iff op args B.obj (x z) (y z)).1 (h z)
    exact ⟨↾fun z => (step z).choose, fun {a} i z => (step z).choose_spec.1 i,
      (actualOperation_iff B op _ y).2 fun z => (step z).choose_spec.2⟩
  · rintro ⟨v, hv, hy⟩ z
    exact (Term.evaluates_app_iff op args B.obj (x z) (y z)).2
      ⟨v z, fun i => hv i z, (actualOperation_iff B op v y).1 hy z⟩

/-- Strict binding computes a value for the initializer even when its variable
does not occur in the body. The body receives the original tuple extended by that value. -/
theorem let_stages_iff (init : Term T.signature Γ s) (body : Term T.signature (s :: Γ) r)
    (x : Z ⟶ Assignment B.obj.carrier Γ) (y : Z ⟶ B.obj.carrier r) :
    (termStages B (.letBind init body)).holds x y ↔
      ∃ v : Z ⟶ B.obj.carrier s, (termStages B init).holds x v ∧
        (termStages B body).holds (↾fun z => Assignment.cons (v z) (x z)) y := by
  constructor
  · intro h
    have step (z : Z) := (Term.evaluates_let_iff init body B.obj (x z) (y z)).1 (h z)
    exact ⟨↾fun z => (step z).choose, fun z => (step z).choose_spec.1, fun z => (step z).choose_spec.2⟩
  · rintro ⟨v, hv, hy⟩ z
    exact (Term.evaluates_let_iff init body B.obj (x z) (y z)).2 ⟨v z, hv z, hy z⟩

end SHIGURE.SemanticChanges.NativeCartesian
