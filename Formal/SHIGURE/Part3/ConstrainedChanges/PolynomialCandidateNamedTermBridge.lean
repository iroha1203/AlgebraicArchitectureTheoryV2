import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSignature
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMixedTermRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITerms

/-! # Exact named terms and their coefficient compilation -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {k : Type u} [CommRing k]
variable {C : V.ChartDeclarations} {N : V.NativeSource k} {v : Fin V.vertexCount}

/-- Retype admissible coordinate notation as original syntax. The support
check inspects both subterms of a strict binding before evaluation. -/
def selectNamedTerm : ∀ {Γ s} (t : SHIGURE.Term (V.partISignature v k) Γ s),
    C.supports t → SHIGURE.Term (namedSignature C N v) Γ s
  | _, _, .var i, _ => .var i
  | Γ, _, .app (.total f) args, h =>
    SHIGURE.Term.app (sig := namedSignature C N v) (Γ := Γ)
      (Operation.total (Subtype.mk f h.1)) (fun i => selectNamedTerm (args i) (h.2 i))
  | Γ, _, .app (.quantity q) args, h =>
    SHIGURE.Term.app (sig := namedSignature C N v) (Γ := Γ)
      (Operation.quantity (Sum.inl q)) (fun i => selectNamedTerm (args i) (h.2 i))
  | _, _, .app (.partialOp p) _, _ => p.elim
  | _, _, .letBind init body, h => .letBind (selectNamedTerm init h.1) (selectNamedTerm body h.2)

/-- Expand an original term into coefficient notation. The shorthand
for a native component uses its original vector realization only in the
compiler's language. The named term remains available for substitution,
totality and Law derivations. -/
def liftNamedTerm : ∀ {Γ s}, SHIGURE.Term (namedSignature C N v) Γ s →
    SHIGURE.Term (V.partISignature v k) Γ s
  | _, _, .var i => .var i
  | Γ, _, .app (.total f) args =>
    SHIGURE.Term.app (sig := V.partISignature v k) (Γ := Γ)
      (Operation.total f.val) (fun i => liftNamedTerm (args i))
  | Γ, _, .app (.quantity (Sum.inl q)) args =>
    SHIGURE.Term.app (sig := V.partISignature v k) (Γ := Γ)
      (Operation.quantity q) (fun i => liftNamedTerm (args i))
  | Γ, _, .app (.quantity (Sum.inr q)) args =>
    let value := SHIGURE.Term.app (sig := V.partISignature v k) (Γ := Γ)
      (Operation.quantity q.vectorName) (fun i => liftNamedTerm (args i))
    partIApplyBuiltin (V := V) (v := v) (k := k)
      (.coordinate ⟨V.output q.primitive.val, V.outputAt v q.primitive.val q.primitive.property⟩ q.fixed q.index)
      (.cons value .empty)
  | _, _, .app (.partialOp p) _ => p.elim
  | _, _, .letBind init body => .letBind (liftNamedTerm init) (liftNamedTerm body)

/-- Selecting names from a supported original term and then writing it out
recovers exactly the term, retaining all argument positions and bindings. -/
theorem liftNamedTerm_selectNamedTerm {Γ s} (t : SHIGURE.Term (V.partISignature v k) Γ s)
    (h : C.supports t) :
    liftNamedTerm (selectNamedTerm (N := N) t h) = t := by
  induction t with
  | var i => rfl
  | app op args ih =>
    cases op with
    | total f =>
      change SHIGURE.Term.app (.total f) (fun i => liftNamedTerm (selectNamedTerm (N := N) (args i) (h.2 i))) =
        SHIGURE.Term.app (.total f) args
      apply congrArg (SHIGURE.Term.app (.total f))
      funext s i
      exact ih i (h.2 i)
    | quantity q =>
      change SHIGURE.Term.app (.quantity q) (fun i => liftNamedTerm (selectNamedTerm (N := N) (args i) (h.2 i))) =
        SHIGURE.Term.app (.quantity q) args
      apply congrArg (SHIGURE.Term.app (.quantity q))
      funext s i
      exact ih i (h.2 i)
    | partialOp p => exact p.elim
  | letBind init body hi hb =>
    exact congrArg₂ SHIGURE.Term.letBind (hi h.1) (hb h.2)

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

/-- The coefficient notation has the actual named term's value on every
test algebra and every assignment, including when it contains bindings. -/
theorem liftNamedTerm_value (c : k →+* R) (A : SemanticData V.signature R)
    {Γ s} (t : SHIGURE.Term (namedSignature C N v) Γ s) :
    ∀ e : Assignment (V.partICarrier v T) Γ,
      (liftNamedTerm t).totalValue (partIStructure c A) e =
        t.totalValue (namedStructure C N c A) e := by
  induction t with
  | var i =>
    intro e
    rfl
  | app op args ih =>
    intro e
    have values : (⟨fun i => (liftNamedTerm (args i)).totalValue (partIStructure c A) e⟩ :
        Assignment (V.partICarrier v T) op.arity.inputs) =
        ⟨fun i => (args i).totalValue (namedStructure C N c A) e⟩ :=
      Assignment.ext (fun i => ih i e)
    cases op with
    | total f =>
      exact congrArg ((partIStructure (v := v) (T := T) c A).total f.val) values
    | quantity q =>
      cases q with
      | inl q =>
        exact congrArg ((partIStructure (v := v) (T := T) c A).quantity q) values
      | inr q =>
        exact congrArg (nativeComponentValue (T := T) A q) values
    | partialOp p => exact p.elim
  | letBind init body hi hb =>
    intro e
    change (liftNamedTerm body).totalValue (partIStructure c A)
        (.cons ((liftNamedTerm init).totalValue (partIStructure c A) e) e) =
      body.totalValue (namedStructure C N c A) (.cons (init.totalValue (namedStructure C N c A) e) e)
    exact (hb _).trans (by rw [hi e])

/-- Compile the literal named term with arbitrary typed coordinate inputs. -/
def buildNamedTerm {Γ s} {n : ℕ} (t : SHIGURE.Term (namedSignature C N v) Γ s)
    (e : Assignment (PartICoordinateInput (v := v) k n) Γ) : PartICoordinateInput (v := v) k n s :=
  buildPartITerm (liftNamedTerm t) e

/-- The generated coordinates evaluate to the original named term's value
with the same input assignment. -/
theorem eval_buildNamedTerm (c : k →+* R) (A : SemanticData V.signature R) {n : ℕ}
    (x : Fin n → T) {Γ s} (t : SHIGURE.Term (namedSignature C N v) Γ s)
    (e : Assignment (PartICoordinateInput (v := v) k n) Γ) :
    evalPartICoordinateInput c A x s (buildNamedTerm t e) =
      t.totalValue (namedStructure C N c A) (e.map (evalPartICoordinateInput c A x)) :=
  (eval_buildPartITerm c A x (liftNamedTerm t) e).trans
    (liftNamedTerm_value c A t (e.map (evalPartICoordinateInput c A x)))

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
