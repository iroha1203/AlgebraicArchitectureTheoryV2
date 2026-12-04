import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLocalPolynomialLaws
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateDeclaredQuantitySyntax

/-! # Recognize and lower the original scalar Laws of each vertex

Implementation notes. Vertex support is read from the actual context and term
constructors. The ambient scalar language also has diagram arrows and
external frame sorts, which cannot occur in a vertex-local declaration.
A supported Law is retyped in the original vertex language with the same
input variables, primitive names, coefficient operations and output readings.

The same compiler works on the native primitive subfamily. Its labels are
returned to the original names using the map that defines that subsignature.
This accounts for both scalar Law inputs without maintaining duplicated
formulas or asking the caller for a proof of agreement between two ASTs.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE.SemanticChanges

variable {V : VertexSignatures} {k R T : Type u} [CommRing R]
variable {m : ℕ} (original : Fin m → Fin V.primitiveCount)

/-- The diagram signature on a reindexed collection of its primitive names.
All sorts, ranks, parameters and diagram arrows retain their original indexes. -/
def scalarLawSignature : DiagramSignature :=
  { V.signature with
    primitiveCount := m
    arity f := V.signature.arity (original f)
    input f := V.signature.input (original f)
    output f := V.signature.output (original f)
    degree f := V.signature.degree (original f)
    fixedPrimitive f := V.signature.fixedPrimitive (original f)
    fixedPrimitive_input f h := V.signature.fixedPrimitive_input (original f) h
    fixedPrimitive_output f h := V.signature.fixedPrimitive_output (original f) h }

/-- Read the same ambient maps using the reindexed primitive names. -/
def scalarLawData (A : SemanticData V.signature R) : SemanticData (scalarLawSignature (V := V) original) R where
  primitive f j := A.primitive (original f) j
  edge := A.edge
  frame := A.frame
  frameInverse := A.frameInverse
  parameter := A.parameter

namespace ScalarLawCompiler

private abbrev D := scalarLawSignature (V := V) original
variable (v : Fin V.vertexCount)

/-- A numbered source sort occurs at this vertex as an original carrier. -/
abbrev SortOccurrence (s : Fin (D (V := V) original).typedShape.sortCount) :=
  {r : V.SortAt v // (D (V := V) original).originalSort r.val = s}

/-- A numbered sort from an original carrier determines its vertex sort uniquely. -/
theorem sort_eq {s} (a b : SortOccurrence (V := V) original v s) : a = b := by
  apply Subtype.ext
  apply Subtype.ext
  exact Sum.inl.inj ((D (V := V) original).typedSortEquiv.injective (a.property.trans b.property.symm))

/-- A supported sort keeps the original carrier rank. -/
theorem sort_rank {r} (s : SortOccurrence (V := V) original v r) :
    (D (V := V) original).typedShape.rank r = V.rank s.val.val :=
  (congrArg (D (V := V) original).typedShape.rank s.property.symm).trans ((D (V := V) original).typedRank_original _)

private theorem sort_fixed {r} (s : SortOccurrence (V := V) original v r) (h : (D (V := V) original).typedShape.fixedSort r) :
    V.signature.fixedSort s.val.val := by
  rw [← s.property] at h
  simpa only [DiagramSignature.typedShape, DiagramSignature.originalSort, Equiv.symm_apply_apply] using h

variable {q : ℕ} {Γ : Fin q → Fin (D (V := V) original).typedShape.sortCount}

/-- The original typed expression uses only this vertex's primitive declarations.
Its sorts are supplied by the supported input tuple, primitive arities and result sort. -/
def typedSupports : ∀ {s}, (D (V := V) original).typedShape.Term k Γ s → Prop
  | _, .variable _ => True
  | _, .primitive f args =>
    (V.primitiveOwner (original f)).At v ∧ ∀ i, typedSupports (args i)
  | _, .arrow _ _ => False
  | _, .zero _ => True
  | _, .add a b => typedSupports a ∧ typedSupports b
  | _, .smul _ t => typedSupports t

/-- The supported variable context of the retyped local polynomial term. -/
abbrev Context (inputs : ∀ i, SortOccurrence (V := V) original v (Γ i)) : Fin q → V.SortAt v :=
  fun i => (inputs i).val

private def inputSort (f : V.PrimitiveAt v) (i : Fin (V.arity f.val)) :
    SortOccurrence (V := V) original v ((D (V := V) original).originalSort (V.input f.val i)) :=
  ⟨⟨V.input f.val i, V.inputAt v f.val f.property i⟩, rfl⟩

private def outputSort (f : V.PrimitiveAt v) :
    SortOccurrence (V := V) original v ((D (V := V) original).originalSort (V.output f.val)) :=
  ⟨⟨V.output f.val, V.outputAt v f.val f.property⟩, rfl⟩

/-- Convert the exact original typed term into the local polynomial term
syntax without admitting diagram arrows. -/
def typedToLocal (inputs : ∀ i, SortOccurrence (V := V) original v (Γ i)) :
    ∀ {r} (t : (D (V := V) original).typedShape.Term k Γ r) (s : SortOccurrence (V := V) original v r),
      typedSupports (V := V) original v t → V.TargetTerm v k (Context (V := V) original v inputs) s.val
  | _, .variable i, s, _ =>
    (congrArg Subtype.val (sort_eq (V := V) original v (inputs i) s)) ▸ .var i
  | _, .primitive f args, s, h =>
    let p : V.PrimitiveAt v := ⟨original f, h.1⟩
    (congrArg Subtype.val (sort_eq (V := V) original v (outputSort (V := V) original v p) s)) ▸
      .primitive p (fun i => typedToLocal inputs (args i) (inputSort (V := V) original v p i) (h.2 i))
  | _, .arrow _ _, _, h => False.elim h
  | _, .zero _, s, _ => .zero s.val
  | _, .add a b, s, h => .add (typedToLocal inputs a s h.1) (typedToLocal inputs b s h.2)
  | _, .smul a t, s, h => .smul a (typedToLocal inputs t s h)

variable [CommRing k] [CommRing T] [Algebra R T]
variable (c : k →+* R) (A : SemanticData V.signature R)

private def typedInputs (inputs : ∀ i, SortOccurrence (V := V) original v (Γ i))
    (x : ∀ i, Fin (V.rank (Context (V := V) original v inputs i).val) → T) :
    ∀ i, Fin ((D (V := V) original).typedShape.rank (Γ i)) → T :=
  fun i j => x i (Fin.cast (sort_rank (V := V) original v (inputs i)) j)

/-- The local term evaluates to the original typed vector in the same natural maps. -/
theorem typedToLocal_eval (inputs : ∀ i, SortOccurrence (V := V) original v (Γ i))
    (x : ∀ i, Fin (V.rank (Context (V := V) original v inputs i).val) → T) :
    ∀ {r} (t : (D (V := V) original).typedShape.Term k Γ r) (s : SortOccurrence (V := V) original v r)
      (h : typedSupports (V := V) original v t) (j : Fin ((D (V := V) original).typedShape.rank r)),
    (scalarLawData (V := V) original A).evalTyped c (typedInputs (V := V) original v inputs x) t j =
      (typedToLocal (V := V) original v inputs t s h).value c A x (Fin.cast (sort_rank (V := V) original v s) j)
  | _, .variable i, s, _, j => by
    have same := sort_eq (V := V) original v (inputs i) s
    subst s
    rfl
  | _, .primitive f args, s, h, j => by
    let p : V.PrimitiveAt v := ⟨original f, h.1⟩
    have same := sort_eq (V := V) original v (outputSort (V := V) original v p) s
    subst s
    let j' := Fin.cast ((D (V := V) original).typedRank_original (V.output (original f))) j
    change (A.primitive (original f) j').run
      (fun z => (scalarLawData (V := V) original A).evalTyped c (typedInputs (V := V) original v inputs x)
        (args z.1) (((D (V := V) original).typedInputEquiv f) z).2) =
      (A.primitive (original f) j').run
        (fun z => (typedToLocal (V := V) original v inputs (args z.1)
          (inputSort (V := V) original v p z.1) (h.2 z.1)).value c A x z.2)
    refine congrArg (A.primitive (original f) j').run (funext fun z => ?_)
    refine (typedToLocal_eval inputs x (args z.1) (inputSort (V := V) original v p z.1) (h.2 z.1)
      (((D (V := V) original).typedInputEquiv f) z).2).trans ?_
    exact congrArg
      ((typedToLocal (V := V) original v inputs (args z.1) (inputSort (V := V) original v p z.1)
        (h.2 z.1)).value c A x) (Fin.ext rfl)
  | _, .arrow _ _, _, h, _ => False.elim h
  | _, .zero _, _, _, _ => rfl
  | _, .add a b, s, h, j =>
    congrArg₂ (· + ·) (typedToLocal_eval inputs x a s h.1 j) (typedToLocal_eval inputs x b s h.2 j)
  | _, .smul a t, s, h, j =>
    congrArg (algebraMap R T (c a) * ·) (typedToLocal_eval inputs x t s h j)

/-- Reading a scalar is local exactly when the fixed observation and its
original argument term are local, or the retained parameter is declared here. -/
def probeSupports : ScalarProbe (D (V := V) original) k Γ → Prop
  | .coordinate r _ t _ => Nonempty (SortOccurrence (V := V) original v r) ∧ typedSupports (V := V) original v t
  | .parameter p => V.parameterAt v p

/-- The support of a scalar expression is the joint support of its actual observations. -/
def formulaSupports : ScalarFormula (D (V := V) original) k Γ → Prop
  | .scalar _ => True
  | .variable p => probeSupports (V := V) original v p
  | .add a b => formulaSupports a ∧ formulaSupports b
  | .mul a b => formulaSupports a ∧ formulaSupports b

/-- Retype a supported observation with its original fixed coordinate or parameter. -/
def probeToLocal (inputs : ∀ i, SortOccurrence (V := V) original v (Γ i)) :
    (p : ScalarProbe (D (V := V) original) k Γ) → probeSupports (V := V) original v p →
      V.TargetScalar v k (Context (V := V) original v inputs)
  | .coordinate _ fixed t j, h =>
    let s := Classical.choice h.1
    .coordinateAt s.val (sort_fixed (V := V) original v s fixed)
      (typedToLocal (V := V) original v inputs t s h.2) (Fin.cast (sort_rank (V := V) original v s) j)
  | .parameter p, h => .parameter p h

/-- Retype the original polynomial syntax with its original observations at the leaves. -/
def formulaToLocal (inputs : ∀ i, SortOccurrence (V := V) original v (Γ i)) :
    (e : ScalarFormula (D (V := V) original) k Γ) → formulaSupports (V := V) original v e →
      V.TargetScalar v k (Context (V := V) original v inputs)
  | .scalar a, _ => .scalar a
  | .variable p, h => probeToLocal (V := V) original v inputs p h
  | .add a b, h => .add (formulaToLocal inputs a h.1) (formulaToLocal inputs b h.2)
  | .mul a b, h => .mul (formulaToLocal inputs a h.1) (formulaToLocal inputs b h.2)

/-- The retyped observations and ring expressions have the original value over every test algebra. -/
theorem formulaToLocal_eval (inputs : ∀ i, SortOccurrence (V := V) original v (Γ i))
    (x : ∀ i, Fin (V.rank (Context (V := V) original v inputs i).val) → T) :
    ∀ e (h : formulaSupports (V := V) original v e),
      ScalarFormula.eval c (scalarLawData (V := V) original A) (typedInputs (V := V) original v inputs x) e =
        (formulaToLocal (V := V) original v inputs e h).value c A x
  | .scalar _, _ => rfl
  | .variable (.coordinate _ _ t j), h =>
    typedToLocal_eval original v c A inputs x t (Classical.choice h.1) h.2 j
  | .variable (.parameter _), _ => rfl
  | .add a b, h =>
    congrArg₂ (· + ·) (formulaToLocal_eval inputs x a h.1) (formulaToLocal_eval inputs x b h.2)
  | .mul a b, h =>
    congrArg₂ (· * ·) (formulaToLocal_eval inputs x a h.1) (formulaToLocal_eval inputs x b h.2)

/-- Test whether the entire context and both sides of the scalar Law can be
retyped at the given vertex. Declaration ownership is recorded separately. -/
def OccursAt (e : ScalarLaw (D (V := V) original) k) : Prop :=
  (∀ i, Nonempty (SortOccurrence (V := V) original v (e.lawContext i))) ∧
    formulaSupports (V := V) original v e.left ∧ formulaSupports (V := V) original v e.right

section NativeSupport
variable {kind : Fin m → Bool} {n : ℕ} {ctx : Fin n → Fin V.carrierCount}
omit [CommRing k] in
private theorem nativeWordSupports (ops : ∀ f, (V.primitiveOwner (original f)).At v) :
    ∀ {s : Fin (D (V := V) original).carrierCount}
      (t : DeclaredQuantity.Word (D (V := V) original) k kind ctx s),
      typedSupports (V := V) original v t.typed
  | _, .var _ => trivial
  | _, .app f args => ⟨ops f.val, fun i => nativeWordSupports ops (args i)⟩
  | _, .zero _ => trivial
  | _, .plus a b => ⟨nativeWordSupports ops a, nativeWordSupports ops b⟩
  | _, .scale _ t => nativeWordSupports ops t

private theorem nativeFormulaSupports (ops : ∀ f, (V.primitiveOwner (original f)).At v)
    (t : DeclaredQuantity.Source (D (V := V) original) k kind ctx) :
    formulaSupports (V := V) original v t.formula := by
  induction t with
  | scalar _ => exact trivial
  | quantity p args =>
    let f : V.PrimitiveAt v := ⟨original p.val.1, ops p.val.1⟩
    exact ⟨⟨outputSort (V := V) original v f⟩,
      ops p.val.1, fun i => nativeWordSupports original v ops (args i)⟩
  | add a b ha hb => exact ⟨ha, hb⟩
  | mul a b ha hb => exact ⟨ha, hb⟩
  | neg a ha => exact ⟨trivial, ha⟩

/-- A native normal form is supported when the vertex contains its context
and the entire native primitive subfamily. -/
theorem native_compile_occursAt (ops : ∀ f, (V.primitiveOwner (original f)).At v)
    (e : DeclaredQuantity.Law (D (V := V) original) k kind)
    (ctxAt : ∀ i, (V.sortOwner (e.ctx i)).At v) :
    OccursAt (V := V) original v e.compile :=
  ⟨fun i => ⟨⟨⟨e.ctx i, ctxAt i⟩, rfl⟩⟩,
    nativeFormulaSupports original v ops e.lhs, nativeFormulaSupports original v ops e.rhs⟩

end NativeSupport

/-- Build the Part I input Law from that original occurrence and its location. -/
def localLaw (e : ScalarLaw (D (V := V) original) k) (h : OccursAt (V := V) original v e) : LocalScalarLaw V k :=
  let inputs i := Classical.choice (h.1 i)
  ⟨v, e.variableCount, Context (V := V) original v inputs,
    formulaToLocal (V := V) original v inputs e.left h.2.1, formulaToLocal (V := V) original v inputs e.right h.2.2⟩

/-- The local Law of a vertex holds on the same candidate from the original scalar conditions. -/
theorem localLaw_holds (e : ScalarLaw (D (V := V) original) k) (h : OccursAt (V := V) original v e)
    (law : e.Holds c (scalarLawData (V := V) original A)) : (localLaw (V := V) original v e h).Holds c A := by
  intro S _ _ x
  let inputs i := Classical.choice (h.1 i)
  exact (formulaToLocal_eval (V := V) original v c A inputs x e.left h.2.1).symm.trans
    ((law S (typedInputs (V := V) original v inputs x)).trans
      (formulaToLocal_eval (V := V) original v c A inputs x e.right h.2.2))

/-- Retyping a supported scalar Law preserves and reflects its solutions, since
the inverse rank casts realize every input of the original context. -/
theorem localLaw_holds_iff (e : ScalarLaw (D (V := V) original) k)
    (h : OccursAt (V := V) original v e) :
    (localLaw (V := V) original v e h).Holds c A ↔ e.Holds c (scalarLawData (V := V) original A) := by
  refine ⟨?_, localLaw_holds original v c A e h⟩
  intro law S _ _ y
  let inputs i := Classical.choice (h.1 i)
  let x i j := y i (Fin.cast (sort_rank (V := V) original v (inputs i)).symm j)
  have restored : typedInputs (V := V) original v inputs x = y := by
    funext i j
    simp [typedInputs, x]
  have left := formulaToLocal_eval (V := V) original v c A inputs x e.left h.2.1
  have right := formulaToLocal_eval (V := V) original v c A inputs x e.right h.2.2
  rw [restored] at left right
  exact left.trans ((law S x).trans right.symm)

end ScalarLawCompiler
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
