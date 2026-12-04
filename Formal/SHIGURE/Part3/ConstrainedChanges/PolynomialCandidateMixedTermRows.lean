import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartISignature

/-! # Coordinate rows for terms with scalar and vector inputs

The terms for authored chart translations are the same typed terms used
by the Part I interpretation. The coefficient compiler substitutes a
scalar expression or a tuple of coordinate expressions at every input.
In particular, chart assembly can take coefficient variables as inputs.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {v : Fin V.vertexCount} {k R T : Type u} {n : ℕ}

/-- The coefficient expression at a scalar sort and the full coordinate
tuple at each vector sort. -/
def PartICoordinateInput (k : Type u) (n : ℕ) : V.PartISort v → Type u
  | none => V.signature.CoordinateTerm k n
  | some s => Fin (V.rank s.down.val) → V.signature.CoordinateTerm k n

variable [CommRing k] [CommRing R] [CommRing T] [Algebra R T]

/-- Evaluate coordinate expressions on the independently supplied actual maps. -/
def evalPartICoordinateInput (c : k →+* R) (A : SemanticData V.signature R) (x : Fin n → T) :
    (s : V.PartISort v) → PartICoordinateInput k n s → V.partICarrier v T s
  | none, t => (A.eval c x t : T)
  | some _, t => fun j => (A.eval c x (t j) : T)

private def buildBuiltin (b : V.PartIBuiltin v k) :
    Assignment (PartICoordinateInput k n) (V.partIBuiltinArity v b).inputs →
      PartICoordinateInput k n (V.partIBuiltinArity v b).output :=
  match b with
  | .vectorZero _ => fun _ _ => .scalar 0
  | .vectorAdd _ => fun e j => .add (e .here j) (e (.there .here) j)
  | .vectorSmul _ => fun e j => .mul (e .here) (e (.there .here) j)
  | .scalarConstant a => fun _ => .scalar a
  | .scalarParameter p _ => fun _ => .parameter p
  | .scalarAdd => fun e => .add (e .here) (e (.there .here))
  | .scalarMul => fun e => .mul (e .here) (e (.there .here))
  | .coordinate _ _ j => fun e => e .here j
  | .vectorOfCoordinates s _ => fun e j =>
      e (finVar (fun _ : Fin (V.rank s.val) => (none : V.PartISort v)) j)

private def buildPrimitive (p : V.PrimitiveAt v)
    (e : Assignment (PartICoordinateInput k n) (V.partIPrimitiveArity v p).inputs) :
    PartICoordinateInput k n (V.partIPrimitiveArity v p).output :=
  fun j => .primitive p.val (fun z => e (finVar (V.partIPrimitiveInput v p) z.1) z.2) j

private def buildOperation (op : Operation (V.partISignature v k)) :
    Assignment (PartICoordinateInput k n) op.arity.inputs → PartICoordinateInput k n op.arity.output :=
  match op with
  | .total (.inl b) => buildBuiltin b
  | .total (.inr p) => buildPrimitive p.val
  | .quantity p => buildPrimitive p.down.val
  | .partialOp p => p.elim

/-- Substitute formal coordinates into the actual Part I term. A strict
binding substitutes the already compiled input in the extended context. -/
def buildPartITerm : ∀ {Γ s}, SHIGURE.Term (V.partISignature v k) Γ s →
    Assignment (PartICoordinateInput k n) Γ → PartICoordinateInput k n s
  | _, _, .var i, e => e i
  | _, _, .app op args, e => buildOperation op ⟨fun i => buildPartITerm (args i) e⟩
  | _, _, .letBind init body, e => buildPartITerm body (.cons (buildPartITerm init e) e)

variable (c : k →+* R) (A : SemanticData V.signature R) (x : Fin n → T)

private theorem eval_buildBuiltin (b : V.PartIBuiltin v k)
    (e : Assignment (PartICoordinateInput k n) (V.partIBuiltinArity v b).inputs) :
    evalPartICoordinateInput c A x _ (buildBuiltin b e) =
      partIBuiltinValue c A b (e.map (evalPartICoordinateInput c A x)) := by
  cases b
  case vectorZero s =>
    funext j
    change algebraMap R T (c 0) = 0
    simp only [map_zero]
  all_goals rfl

private theorem eval_buildPrimitive (p : V.PrimitiveAt v)
    (e : Assignment (PartICoordinateInput k n) (V.partIPrimitiveArity v p).inputs) :
    evalPartICoordinateInput c A x _ (buildPrimitive p e) =
      partIPrimitiveValue A p (e.map (evalPartICoordinateInput c A x)) :=
  rfl

/-- Every compiled term has its actual Part I value on the same assignment
and test algebra, for inputs of either sort. -/
theorem eval_buildPartITerm {Γ s} (t : SHIGURE.Term (V.partISignature v k) Γ s) :
    ∀ e : Assignment (PartICoordinateInput k n) Γ,
      evalPartICoordinateInput c A x s (buildPartITerm t e) =
        t.totalValue (partIStructure c A) (e.map (evalPartICoordinateInput c A x)) := by
  induction t with
  | var i =>
    intro e
    rfl
  | app op args ih =>
    intro e
    let values : Assignment (PartICoordinateInput k n) op.arity.inputs :=
      ⟨fun i => buildPartITerm (args i) e⟩
    have argsEval : values.map (evalPartICoordinateInput c A x) =
        ⟨fun i => (args i).totalValue (partIStructure c A) (e.map (evalPartICoordinateInput c A x))⟩ :=
      Assignment.ext (fun i => ih i e)
    cases op with
    | total f =>
      cases f with
      | inl b =>
        exact (eval_buildBuiltin c A x b values).trans (congrArg (partIBuiltinValue c A b) argsEval)
      | inr p =>
        exact (eval_buildPrimitive c A x p.val values).trans (congrArg (partIPrimitiveValue A p.val) argsEval)
    | quantity p =>
      exact (eval_buildPrimitive c A x p.down.val values).trans
        (congrArg (partIPrimitiveValue A p.down.val) argsEval)
    | partialOp p => exact p.elim
  | letBind init body hi hb =>
    intro e
    change evalPartICoordinateInput c A x _
        (buildPartITerm body (.cons (buildPartITerm init e) e)) =
      body.totalValue (partIStructure c A)
        (.cons (init.totalValue (partIStructure c A) (e.map (evalPartICoordinateInput c A x)))
          (e.map (evalPartICoordinateInput c A x)))
    exact (hb (.cons (buildPartITerm init e) e)).trans (by
      rw [Assignment.map_cons, hi e])

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
