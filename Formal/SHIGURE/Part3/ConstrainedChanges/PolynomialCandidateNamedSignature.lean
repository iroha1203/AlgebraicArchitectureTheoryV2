import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateAuthoredCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNativeSource
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIComparisons

/-! # Named vertex signatures and coordinate notation

Original declarations determine the structural language. Private coordinate
operations used solely in written coefficient conditions are absent from
that language. The compiler may nevertheless use the full coordinate
notation, including a readout expression for a named native component.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {k : Type u} [CommRing k]

/-- The original native profile and Law declarations for these vertices. -/
abbrev NativeSource (V : VertexSignatures) (k : Type u) [CommRing k] :=
  NativeTyping.Source V.signature k V.kind V.vertexCount

/-- The native profile's original scalar quantity components present at a vertex.
These are genuine native quantity names, distinct from chart readout notation. -/
abbrev NativeComponentAt (N : V.NativeSource k) (v : Fin V.vertexCount) :=
  {q : DeclaredQuantity.Component N.profile.signature N.profile.quantityKind //
    (V.primitiveOwner (N.profile.original q.val.1)).At v}

namespace NativeComponentAt

variable {N : V.NativeSource k} {v : Fin V.vertexCount}

/-- The original vertex primitive supplying the native component. -/
def primitive (q : NativeComponentAt N v) : V.PrimitiveAt v :=
  ⟨N.profile.original q.val.val.1, q.property⟩

/-- The component is selected by its original coordinate index. -/
def index (q : NativeComponentAt N v) : Fin (V.rank (V.output q.primitive.val)) :=
  q.val.val.2

/-- The native name retains the original primitive's quantity tag. -/
theorem marked (q : NativeComponentAt N v) : V.kind q.primitive.val = true :=
  q.val.property.1

/-- The native scalar component is taken at its original fixed value sort. -/
theorem fixed (q : NativeComponentAt N v) : V.signature.fixedSort (V.output q.primitive.val) :=
  q.val.property.2

/-- The named native component takes the original ordered vector arguments
and has the fixed coefficient sort as result. -/
def arity (q : NativeComponentAt N v) : SHIGURE.Arity (V.PartISort v) :=
  ⟨(V.partIPrimitiveArity v q.primitive).inputs, none⟩

/-- The underlying vector operation has the same original quantity tag. -/
def vectorName (q : NativeComponentAt N v) : (V.partISignature v k).Quantity :=
  ⟨⟨q.primitive, q.marked⟩⟩

end NativeComponentAt

/-- The exact ordinary language of a vertex. The full coordinate writing
language is used only for coefficient compilation. -/
def namedSignature (C : V.ChartDeclarations) (N : V.NativeSource k)
    (v : Fin V.vertexCount) : SHIGURE.Signature.{u} where
  SortType := V.PartISort v
  Total := {f : (V.partISignature v k).Total // C.includesOperation (Operation.total f)}
  Rel := PEmpty
  Partial := PEmpty
  Quantity := (V.partISignature v k).Quantity ⊕ V.NativeComponentAt N v
  totalArity f := (V.partISignature v k).totalArity f.val
  relInputs r := r.elim
  partialArity p := p.elim
  quantityArity := Sum.elim (V.partISignature v k).quantityArity NativeComponentAt.arity

/-- All named polynomial declarations are total. -/
instance namedSignature_isEmptyPartial (C : V.ChartDeclarations) (N : V.NativeSource k)
    (v : Fin V.vertexCount) : IsEmpty (namedSignature C N v).Partial :=
  ⟨PEmpty.elim⟩

variable {v : Fin V.vertexCount} {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

/-- The native name is interpreted by the selected original primitive
component, with no additional coefficient or value in a candidate. -/
def nativeComponentValue {N : V.NativeSource k} (A : SemanticData V.signature R)
    (q : V.NativeComponentAt N v)
    (x : Assignment (V.partICarrier v T) q.arity.inputs) : T :=
  (A.primitive q.primitive.val q.index).run
    (fun j => x (finVar (V.partIPrimitiveInput v q.primitive) j.1) j.2)

/-- Realize all named operations and quantities on exactly the candidate's
original carriers. Their values agree with the coefficient compiler. -/
def namedStructure (C : V.ChartDeclarations) (N : V.NativeSource k)
    (c : k →+* R) (A : SemanticData V.signature R) :
    SHIGURE.Structure (namedSignature C N v) where
  carrier := V.partICarrier v T
  total f := (partIStructure (T := T) c A).total f.val
  quantity
    | .inl q => (partIStructure (T := T) c A).quantity q
    | .inr q => nativeComponentValue A q
  relation r := r.elim
  partialDomain p := p.elim
  partialValue p := p.elim

private theorem nativeComponent_comm {N : V.NativeSource k} {A B : SemanticData V.signature R}
    (m : SemanticComparison A B) (q : V.NativeComponentAt N v)
    (x : Assignment (V.partICarrier v T) q.arity.inputs) :
    nativeComponentValue A q x = nativeComponentValue B q (x.map (partIComparisonCarrier m)) := by
  let p := q.primitive
  let read (e : Assignment (V.partICarrier v T) q.arity.inputs) :
      V.signature.InputCoordinate p.val → T :=
    fun j => e (finVar (V.partIPrimitiveInput v p) j.1) j.2
  let lhs (j : Fin (V.rank (V.output p.val))) := (A.primitive p.val j).run (read x)
  let rhs (j : Fin (V.rank (V.output p.val))) :=
    (B.primitive p.val j).run (read (x.map (partIComparisonCarrier m)))
  have compared : m.onCarrier (S := T) (V.output p.val) lhs = rhs :=
    m.primitive (S := T) p.val (read x)
  have fixed := partIComparison_fixedCarrier_apply (T := T) m (V.output p.val) q.fixed lhs
  exact congrFun (fixed.symm.trans compared) q.index

/-- Each original candidate comparison is a structure map on the entire
named signature, including the actual native scalar quantity names. -/
def namedComparisonMap (C : V.ChartDeclarations) (N : V.NativeSource k)
    (c : k →+* R) {A B : SemanticData V.signature R} (m : SemanticComparison A B) :
    StructureMap
      (namedStructure (v := v) (T := T) C N c A) (namedStructure (v := v) (T := T) C N c B) where
  onSort := partIComparisonCarrier m
  total_comm f x := (partIChartComparison (v := v) (T := T) c m).total_comm f.val x
  quantity_comm
    | .inl q, x => (partIChartComparison (v := v) (T := T) c m).quantity_comm q x
    | .inr q, x => nativeComponent_comm m q x
  relation_mem r := r.elim
  partial_mem p := p.elim
  partial_comm p := p.elim

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
