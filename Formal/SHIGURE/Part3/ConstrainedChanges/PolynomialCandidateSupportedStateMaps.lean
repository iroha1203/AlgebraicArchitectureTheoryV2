import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartTermSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartILaws

/-! # Structure maps on the operation support of an original translation -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {k : Type u} {v w : Fin V.vertexCount}

/-- Preserve graphs at all operations in the original translation
language, including original quantities and selected chart operations. -/
structure SupportedStateMap (C : V.ChartDeclarations)
    (A B : SHIGURE.Structure (V.partISignature v k)) where
  onSort : ∀ s, A.carrier s → B.carrier s
  graph (op : Operation (V.partISignature v k)) (declared : C.includesOperation op)
      (x : Assignment A.carrier op.arity.inputs) (y : A.carrier op.arity.output) :
    A.Graph op x y → B.Graph op (x.map onSort) (onSort op.arity.output y)

namespace SupportedStateMap

variable {C : V.ChartDeclarations} {A B D : SHIGURE.Structure (V.partISignature v k)}

/-- The identity preserves every declared graph. -/
def id (A : SHIGURE.Structure (V.partISignature v k)) : SupportedStateMap C A A where
  onSort _ x := x
  graph op _ x y h := by
    have same : x.map (fun _ y => y) = x := Assignment.ext (fun _ => rfl)
    rw [same]
    exact h

/-- Compose the actual functions and preserve each graph in turn. -/
def comp (g : SupportedStateMap C B D) (f : SupportedStateMap C A B) : SupportedStateMap C A D where
  onSort s x := g.onSort s (f.onSort s x)
  graph op allowed x y h :=
    g.graph op allowed _ _ (f.graph op allowed x y h)

/-- Every supported term is preserved, including its strict bindings. -/
theorem evaluates (f : SupportedStateMap C A B) {Γ s} (t : SHIGURE.Term (V.partISignature v k) Γ s)
    (allowed : C.supports t) :
    ∀ (x : Assignment A.carrier Γ) (y : A.carrier s), t.Evaluates A x y →
      t.Evaluates B (x.map f.onSort) (f.onSort s y) := by
  revert allowed
  induction t with
  | var i =>
    intro _ x y h
    exact congrArg (f.onSort _) h
  | app op args ih =>
    rintro allowed x y ⟨values, holds, graph⟩
    exact ⟨values.map f.onSort, fun i => ih i (allowed.2 i) x _ (holds i),
      f.graph op allowed.1 values y graph⟩
  | letBind init body hi hb =>
    rintro allowed x y ⟨z, hinit, hbody⟩
    refine ⟨f.onSort _ z, hi allowed.1 x z hinit, ?_⟩
    simpa only [Assignment.map_cons] using hb allowed.2 (.cons z x) y hbody

/-- Pulling a supported map back along a closed translation preserves
the authored graphs of the source interpretation. -/
def pullback [CommRing k] (L : Declarations V k)
    (u : Interpretation (L.partILocalTheory v) (L.partILocalTheory w))
    (closed : C.Closed u.translation)
    {X Y : SHIGURE.Model (L.partILocalTheory w)}
    (f : SupportedStateMap C X.obj Y.obj) :
    SupportedStateMap C (u.pullbackModel X).obj (u.pullbackModel Y).obj := by
  refine {
    onSort := fun s x => f.onSort (u.onSort s) x
    graph := ?_ }
  intro op allowed x y h
  apply (u.pullback_graph_iff Y.obj Y.property _ _ _).mpr
  have same :
      Assignment.mapSorts (X := Y.obj.carrier) u.onSort (x.map (fun s z => f.onSort (u.onSort s) z)) =
        (Assignment.mapSorts (X := X.obj.carrier) u.onSort x).map f.onSort :=
    Assignment.mapSorts_map u.onSort x f.onSort
  let replacement := u.translation.operation op
  have eval := f.evaluates replacement (closed op allowed) _ _
    ((u.pullback_graph_iff X.obj X.property op x y).mp h)
  exact Eq.mpr (congrArg (fun e : Assignment Y.obj.carrier (op.arity.inputs.map u.onSort) =>
    replacement.Evaluates Y.obj e (f.onSort (u.onSort op.arity.output) y)) same) eval

end SupportedStateMap

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
