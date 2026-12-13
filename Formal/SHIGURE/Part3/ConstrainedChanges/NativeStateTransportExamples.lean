import Formal.SHIGURE.Part3.ConstrainedChanges.NativeModelStateTransport
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveModelMaps
import Formal.SHIGURE.Part3.SemanticChanges.OperationWordExamples

/-! # A nonpreserving lift of an actual model arrow

The visible Boolean state is fixed while the auxiliary Boolean toggles.
Projection is an actual model arrow, and the lift choosing auxiliary false
satisfies the triangle equation but does not preserve the unary operation.
-/

namespace SHIGURE.ConstrainedChanges.NativeTransportExamples

open CategoryTheory SHIGURE.SemanticChanges

/-- Signature for the lift test of Theorem 8.16. A single unary symbol suffices to test a section of
the projection against the auxiliary Boolean toggle. -/
def signature : Signature.{0} where
  SortType := Unit
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[()], ()⟩
  relInputs r := nomatch r
  partialArity p := nomatch p
  quantityArity q := nomatch q

/-- Law tests remain independent of the chosen operation values. -/
def theory : Theory := ⟨signature, Empty, fun n => nomatch n⟩

/-- The hidden Boolean toggles, while the visible state stays fixed. -/
def source : Model theory :=
  ⟨{ carrier := fun _ => Bool × Bool
     total := fun _ xs => (xs.head.1, !xs.head.2)
     relation := fun r => nomatch r
     partialDomain := fun p => nomatch p
     partialValue := fun p => nomatch p
     quantity := fun q => nomatch q }, fun n => nomatch n⟩

/-- The visible Boolean has the unary identity operation. -/
def target : Model theory :=
  ⟨{ carrier := fun _ => Bool
     total := fun _ xs => xs.head
     relation := fun r => nomatch r
     partialDomain := fun p => nomatch p
     partialValue := fun p => nomatch p
     quantity := fun q => nomatch q }, fun n => nomatch n⟩

/-- The identity translation's literal replacement AST has its primitive graph. -/
theorem replacement_graph (M : Model theory) (op : Operation signature)
    (xs : Assignment M.obj.carrier op.arity.inputs) (y : M.obj.carrier op.arity.output) :
    ((Interpretation.identity theory).translation.operation op).Evaluates M.obj
      (xs.mapSorts id) y ↔ M.obj.Graph op xs y := by
  apply Term.evaluates_app_at op (fun k => .var (k.mapSorts id)) M.obj
    (xs.mapSorts id) xs ?_ y
  intro s k
  exact (Term.evaluates_var_iff _ _ _ _).2 (Assignment.mapSorts_apply id xs k)

/-- Projection satisfies the raw primitive equations before an arrow is built. -/
theorem projection_preserves : PrimitivePreserves (Interpretation.identity theory)
    source target (fun _ x => x.1) where
  total f xs := by
    apply (replacement_graph target (.total f)
      (xs.map (fun (_ : Unit) (x : Bool × Bool) => x.1))
      ((source.obj.total f xs).1)).2
    exact (target.obj.graph_total_iff f _ _).2 rfl
  relation r := nomatch r
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity q := nomatch q

/-- The whole model arrow is obtained from those original equations. -/
noncomputable def projection : source ⟶ (Interpretation.identity theory).pullback.obj target :=
  projection_preserves.toModelHom

/-- The chosen state lift fixes the auxiliary value to false. -/
def lift (z : Bool) : Bool × Bool := (z, false)

/-- Its triangle commutes on every original visible state. -/
theorem lift_comm (z : Bool) : projection.hom.onSort () (lift z) = z := rfl

/-- This valid arbitrary lift is not an operation-preserving section. -/
theorem lift_not_preserving :
    ¬ ∀ z : Bool, lift (target.obj.total () (Assignment.cons z Assignment.empty)) =
      source.obj.total () (Assignment.cons (lift z) Assignment.empty) := by
  intro preserves
  have impossible : false = true := congrArg Prod.snd (preserves false)
  exact Bool.false_ne_true impossible

/-- The valid nonpreserving lift enters the actual all-transport groupoid. -/
noncomputable def accepted : StateTransportGroupoid (Type) :=
  NativeModelTransport.stateTransport projection Set.univ (fun z => lift z.val)
    (fun z => lift_comm z.val)

/-- The lifted word domain is the domain of this very original translated AST. -/
theorem lifted_word_dom (w : OperationWord signature () ()) (z : Bool)
    (hx : lift z ∈ w.domain source.obj) :
    (OperationWord.translatedEval (S := theory) (T := theory) w
      (Interpretation.identity theory) target.obj z).Dom := by
  exact NativeModelTransport.word_dom projection Set.univ (fun x => lift x.val)
    (fun x => lift_comm x.val) w ⟨z, Set.mem_univ _⟩ hx

/-- Every executable original word still has the observation of its actual translation. -/
theorem lifted_word (w : OperationWord signature () ()) (z : Bool)
    (hx : lift z ∈ w.domain source.obj) :
    (OperationWord.translatedEval (S := theory) (T := theory) w
      (Interpretation.identity theory) target.obj z).get (lifted_word_dom w z hx) =
      ((w.eval source.obj (lift z)).get hx).1 := by
  exact NativeModelTransport.word_observation projection Set.univ (fun x => lift x.val)
    (fun x => lift_comm x.val) w ⟨z, Set.mem_univ _⟩ hx Prod.fst id (fun _ => rfl)

/-- The existing forward-only state map has a valid identity lift on its full domain. -/
def domainLift : TypedTransport.Along DomainExamples.emptyToFull (fun _ => Set.univ) :=
  fun _ => ⟨fun x => x.val, fun _ => rfl⟩

/-- Reflection cannot be obtained from the transport triangle, even with an identity lift. -/
theorem domainLift_not_reflecting : ¬ ReflectsDomains DomainExamples.emptyToFull :=
  DomainExamples.emptyToFull_not_reflecting

/-- Old execution at the lifted point exists while new execution fails. -/
theorem domainLift_execution_fails :
    let w := Quiver.Hom.toPath (a := DomainExamples.SortName.state)
      (b := DomainExamples.SortName.state) ()
    (DomainExamples.fullDomain.run w ()).Dom ∧
      ¬ (DomainExamples.emptyDomain.run w
        (domainLift.map DomainExamples.SortName.state ⟨(), Set.mem_univ _⟩)).Dom := by
  dsimp
  constructor
  · exact ⟨True.intro, True.intro⟩
  · intro h
    exact h.2

end SHIGURE.ConstrainedChanges.NativeTransportExamples
