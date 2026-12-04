import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIContexts

/-! # The Part I signature of a polynomial vertex

Part I terms use named total operations and quantities. The coefficient sort
and its arithmetic, the module operations, and retained coordinate operations
give the Part I interpretation of the polynomial language. Original primitive
symbols retain their original list of arguments, output sort and quantity tag.
A candidate interprets them using its very own natural maps.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

variable (V : VertexSignatures) (v : Fin V.vertexCount)

/-- Part I sorts comprise the original vertex carriers and the coefficient sort. -/
abbrev PartISort : Type u := Option (ULift.{u} (V.SortAt v))

/-- Include a vertex sort in the Part I polynomial signature. -/
def vectorSort (s : V.SortAt v) : V.PartISort v :=
  some ⟨s⟩

/-- The built-in operations of the coefficient-polynomial term language. The
chosen coordinate operations are available only at retained charts. -/
inductive PartIBuiltin (k : Type u)
  | vectorZero (s : V.SortAt v)
  | vectorAdd (s : V.SortAt v)
  | vectorSmul (s : V.SortAt v)
  | scalarConstant (a : k)
  | scalarParameter (i : Fin V.parameterCount) (declared : V.parameterAt v i)
  | scalarAdd
  | scalarMul
  | coordinate (s : V.SortAt v) (fixed : V.signature.fixedSort s.val) (j : Fin (V.rank s.val))
  | vectorOfCoordinates (s : V.SortAt v) (fixed : V.signature.fixedSort s.val)

/-- The argument context and result of each built-in operation. -/
def partIBuiltinArity {k : Type u} : V.PartIBuiltin v k → SHIGURE.Arity (V.PartISort v)
  | .vectorZero s => ⟨[], V.vectorSort v s⟩
  | .vectorAdd s => ⟨[V.vectorSort v s, V.vectorSort v s], V.vectorSort v s⟩
  | .vectorSmul s => ⟨[none, V.vectorSort v s], V.vectorSort v s⟩
  | .scalarConstant _ => ⟨[], none⟩
  | .scalarParameter _ _ => ⟨[], none⟩
  | .scalarAdd => ⟨[none, none], none⟩
  | .scalarMul => ⟨[none, none], none⟩
  | .coordinate s _ _ => ⟨[V.vectorSort v s], none⟩
  | .vectorOfCoordinates s _ => ⟨finContext (fun _ : Fin (V.rank s.val) => none), V.vectorSort v s⟩

/-- The original primitive argument sorts expressed in the Part I signature. -/
def partIPrimitiveInput (p : V.PrimitiveAt v) (i : Fin (V.arity p.val)) : V.PartISort v :=
  V.vectorSort v ⟨V.input p.val i, V.inputAt v p.val p.property i⟩

/-- The original primitive output expressed in the Part I signature. -/
def partIPrimitiveOutput (p : V.PrimitiveAt v) : V.PartISort v :=
  V.vectorSort v ⟨V.output p.val, V.outputAt v p.val p.property⟩

/-- The marked and unmarked primitive operations have their original arities. -/
def partIPrimitiveArity (p : V.PrimitiveAt v) : SHIGURE.Arity (V.PartISort v) :=
  ⟨finContext (V.partIPrimitiveInput v p), V.partIPrimitiveOutput v p⟩

/-- The Part I signature with the original marked quantities and built-in polynomial operations. -/
def partISignature (k : Type u) : SHIGURE.Signature.{u} where
  SortType := V.PartISort v
  Total := V.PartIBuiltin v k ⊕ {p : V.PrimitiveAt v // V.kind p.val = false}
  Rel := PEmpty
  Partial := PEmpty
  Quantity := ULift.{u} {p : V.PrimitiveAt v // V.kind p.val = true}
  totalArity := Sum.elim (V.partIBuiltinArity v) (fun p => V.partIPrimitiveArity v p.val)
  relInputs r := r.elim
  partialArity p := p.elim
  quantityArity p := V.partIPrimitiveArity v p.down.val

/-- Definition 8.5 uses only total operations in the polynomial signature. -/
instance partISignature_isEmptyPartial (k : Type u) : IsEmpty (V.partISignature v k).Partial :=
  ⟨PEmpty.elim⟩

/-- Read the coefficient algebra or a finite free carrier at its Part I sort. -/
def partICarrier (T : Type u) : V.PartISort v → Type u
  | none => T
  | some s => Fin (V.rank s.down.val) → T

variable {V v} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]

/-- The built-in operations evaluate by the given coefficient algebra and
its standard finite free modules. Retained parameters use the candidate value. -/
def partIBuiltinValue (c : k →+* R) (A : SemanticData V.signature R) :
    (b : V.PartIBuiltin v k) →
      Assignment (V.partICarrier v T) (V.partIBuiltinArity v b).inputs →
        V.partICarrier v T (V.partIBuiltinArity v b).output
  | .vectorZero s, _ => (0 : Fin (V.rank s.val) → T)
  | .vectorAdd s, x =>
    let M := Fin (V.rank s.val) → T
    HAdd.hAdd (α := M) (β := M) (γ := M) (x .here) (x (.there .here))
  | .vectorSmul s, x =>
    let M := Fin (V.rank s.val) → T
    HSMul.hSMul (α := T) (β := M) (γ := M) (x .here) (x (.there .here))
  | .scalarConstant a, _ => algebraMap R T (c a)
  | .scalarParameter i _, _ => algebraMap R T (A.parameter i)
  | .scalarAdd, x => HAdd.hAdd (α := T) (β := T) (γ := T) (x .here) (x (.there .here))
  | .scalarMul, x => HMul.hMul (α := T) (β := T) (γ := T) (x .here) (x (.there .here))
  | .coordinate _ _ j, x => x .here j
  | .vectorOfCoordinates s _, x => fun j =>
    x (finVar (fun _ : Fin (V.rank s.val) => (none : V.PartISort v)) j)

/-- The Part I primitive interpretation flattens its typed arguments exactly
as the original natural polynomial operation expects. -/
def partIPrimitiveValue (A : SemanticData V.signature R) (p : V.PrimitiveAt v)
    (x : Assignment (V.partICarrier v T) (V.partIPrimitiveArity v p).inputs) :
    V.partICarrier v T (V.partIPrimitiveArity v p).output :=
  fun j => (A.primitive p.val j).run (fun z => x (finVar (V.partIPrimitiveInput v p) z.1) z.2)

/-- Direct realization of a polynomial record as a Part I structure at a vertex.
This construction requires no Law satisfaction or comparison hypotheses. -/
def partIStructure (c : k →+* R) (A : SemanticData V.signature R) :
    SHIGURE.Structure (V.partISignature v k) where
  carrier := V.partICarrier v T
  total
    | .inl b => partIBuiltinValue c A b
    | .inr p => partIPrimitiveValue A p.val
  quantity p := partIPrimitiveValue A p.down.val
  relation r := r.elim
  partialDomain p := p.elim
  partialValue p := p.elim

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
