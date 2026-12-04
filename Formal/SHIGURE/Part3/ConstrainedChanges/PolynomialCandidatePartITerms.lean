import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartISignature

/-! # Polynomial terms in the Part I syntax

The lowering keeps each original operation symbol and distinguishes ordinary
and marked primitive applications. Its evaluation on a polynomial candidate
agrees with independent evaluation of its original typed polynomial term.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

variable {V : VertexSignatures} {v : Fin V.vertexCount} {k : Type u}
variable {q : ℕ} {Γ : Fin q → V.SortAt v}

private abbrev partIContext (V : VertexSignatures) (v : Fin V.vertexCount)
    {q : ℕ} (Γ : Fin q → V.SortAt v) : List (V.PartISort v) :=
  finContext (fun i => V.vectorSort v (Γ i))

private abbrev PartITerm (V : VertexSignatures) (v : Fin V.vertexCount) (k : Type u)
    (Δ : List (V.PartISort v)) (s : V.PartISort v) :=
  SHIGURE.Term (V.partISignature v k) Δ s

/-- Apply a polynomial-language built-in to the complete Part I argument tuple. -/
def partIApplyBuiltin {Δ : List (V.PartISort v)} (op : V.PartIBuiltin v k)
    (args : Assignment (PartITerm V v k Δ) (V.partIBuiltinArity v op).inputs) :
    PartITerm V v k Δ (V.partIBuiltinArity v op).output :=
  SHIGURE.Term.app (sig := V.partISignature v k) (.total (Sum.inl op)) (fun i => args i)

private def partIApplyPrimitive {Δ : List (V.PartISort v)} (p : V.PrimitiveAt v)
    (args : ∀ i, PartITerm V v k Δ (V.partIPrimitiveInput v p i)) :
    PartITerm V v k Δ (V.partIPrimitiveOutput v p) :=
  let inputs := finAssignment (V.partIPrimitiveInput v p) args
  if h : V.kind p.val = true then
    SHIGURE.Term.app (sig := V.partISignature v k) (.quantity ⟨⟨p, h⟩⟩) (fun i => inputs i)
  else
    SHIGURE.Term.app (sig := V.partISignature v k)
      (.total (Sum.inr ⟨p, Bool.eq_false_of_not_eq_true h⟩)) (fun i => inputs i)

private def twoArgs {S : Type u} {X : S → Type u} {a b : S} (x : X a) (y : X b) :
    Assignment X [a,b] :=
  .cons x (.cons y .empty)

mutual
/-- Lower a typed target vector expression to the actual Part I term syntax. -/
def TargetTerm.toPartI :
    ∀ {s}, V.TargetTerm v k Γ s → PartITerm V v k (partIContext V v Γ) (V.vectorSort v s)
  | _, .var i => .var (finVar (fun j => V.vectorSort v (Γ j)) i)
  | _, .primitive p args => partIApplyPrimitive p (fun i => (args i).toPartI)
  | _, .zero s => partIApplyBuiltin (.vectorZero s) .empty
  | _, .add (s := s) a b => partIApplyBuiltin (.vectorAdd s) (twoArgs a.toPartI b.toPartI)
  | _, .smul (s := s) a t => partIApplyBuiltin (.vectorSmul s)
      (twoArgs (partIApplyBuiltin (.scalarConstant a) .empty) t.toPartI)
  | _, .smulScalar (s := s) a t => partIApplyBuiltin (.vectorSmul s) (twoArgs a.toPartI t.toPartI)
  | _, .fixed s h f => partIApplyBuiltin (.vectorOfCoordinates s (V.shared_is_fixed s.val h))
      (finAssignment (fun _ : Fin (V.rank s.val) => none) (fun i => (f i).toPartI))
  | _, .fixedAt s h f => partIApplyBuiltin (.vectorOfCoordinates s h)
      (finAssignment (fun _ : Fin (V.rank s.val) => none) (fun i => (f i).toPartI))

/-- Lower a local scalar expression to a Part I term of the coefficient sort. -/
def TargetScalar.toPartI :
    V.TargetScalar v k Γ → PartITerm V v k (partIContext V v Γ) none
  | .scalar a => partIApplyBuiltin (.scalarConstant a) .empty
  | .parameter i present => partIApplyBuiltin (.scalarParameter i present) .empty
  | .coordinate s h t j => partIApplyBuiltin (.coordinate s (V.shared_is_fixed s.val h) j)
      (.cons t.toPartI .empty)
  | .coordinateAt s h t j => partIApplyBuiltin (.coordinate s h j) (.cons t.toPartI .empty)
  | .add a b => partIApplyBuiltin .scalarAdd (twoArgs a.toPartI b.toPartI)
  | .mul a b => partIApplyBuiltin .scalarMul (twoArgs a.toPartI b.toPartI)
end

variable {R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]
variable (c : k →+* R) (A : SemanticData V.signature R)

private theorem partIApplyPrimitive_value {Δ : List (V.PartISort v)} (p : V.PrimitiveAt v)
    (args : ∀ i, PartITerm V v k Δ (V.partIPrimitiveInput v p i))
    (e : Assignment (V.partICarrier v T) Δ) :
    (partIApplyPrimitive p args).totalValue (partIStructure (v := v) c A) e =
      fun j => (A.primitive p.val j).run (fun z => (args z.1).totalValue (partIStructure c A) e z.2) := by
  unfold partIApplyPrimitive
  split <;> funext j <;>
    change (A.primitive p.val j).run
      (fun z => ((finAssignment (V.partIPrimitiveInput v p) args) (finVar (V.partIPrimitiveInput v p) z.1)).totalValue
        (partIStructure c A) e z.2) = _ <;> simp only [finAssignment_finVar]

variable (e : Assignment (V.partICarrier v T) (partIContext V v Γ))

/-- Read a coefficient tuple at the original ordered inputs of the target term. -/
def partIInputs (e : Assignment (V.partICarrier v T) (partIContext V v Γ)) :
    ∀ i, Fin (V.rank (Γ i).val) → T :=
  fun i => e (finVar (fun j => V.vectorSort v (Γ j)) i)

mutual
/-- Typed polynomial vector evaluation agrees with total evaluation of the
lowered Part I term on the same candidate structure. -/
theorem TargetTerm.toPartI_value :
    ∀ {s} (t : V.TargetTerm v k Γ s),
      t.toPartI.totalValue (partIStructure c A) e = t.value c A (partIInputs (Γ := Γ) e)
  | _, .var _ => rfl
  | _, .primitive p args => by
    rw [TargetTerm.toPartI, partIApplyPrimitive_value]
    funext j
    exact congrArg (A.primitive p.val j).run (funext fun z =>
      congrFun ((args z.1).toPartI_value) z.2)
  | _, .zero _ => rfl
  | s, .add a b =>
    congrArg₂ (fun x y : Fin (V.rank s.val) → T => x + y) a.toPartI_value b.toPartI_value
  | s, .smul a t =>
    congrArg (fun x : Fin (V.rank s.val) → T => algebraMap R T (c a) • x) t.toPartI_value
  | s, .smulScalar a t =>
    congrArg₂ (fun (r : T) (x : Fin (V.rank s.val) → T) => r • x) a.toPartI_value t.toPartI_value
  | _, .fixed s h f => by
    funext j
    change ((finAssignment (fun _ : Fin (V.rank s.val) => (none : V.PartISort v))
      (fun i => (f i).toPartI)) (finVar (fun _ : Fin (V.rank s.val) => none) j)).totalValue (partIStructure c A) e = _
    rw [finAssignment_finVar]
    exact (f j).toPartI_value
  | _, .fixedAt s h f => by
    funext j
    change ((finAssignment (fun _ : Fin (V.rank s.val) => (none : V.PartISort v))
      (fun i => (f i).toPartI)) (finVar (fun _ : Fin (V.rank s.val) => none) j)).totalValue (partIStructure c A) e = _
    rw [finAssignment_finVar]
    exact (f j).toPartI_value

/-- Typed scalar evaluation agrees with the lowered Part I term at the unchanged
base algebra of the candidate. -/
theorem TargetScalar.toPartI_value :
    ∀ t : V.TargetScalar v k Γ,
      t.toPartI.totalValue (partIStructure c A) e = t.value c A (partIInputs (Γ := Γ) e)
  | .scalar _ => rfl
  | .parameter _ _ => rfl
  | .coordinate _ _ t j => congrFun (t.toPartI_value) j
  | .coordinateAt _ _ t j => congrFun (t.toPartI_value) j
  | .add a b => congrArg₂ (fun x y : T => x + y) a.toPartI_value b.toPartI_value
  | .mul a b => congrArg₂ (fun x y : T => x * y) a.toPartI_value b.toPartI_value
end

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
