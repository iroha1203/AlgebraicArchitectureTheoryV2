import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITranslation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTheoryRelations

/-! # Part I structure maps on the original polynomial primitive signature

The coefficient language used to lower Laws has built-in arithmetic and
coordinate operations. The state morphism preserves the original ordinary
and marked primitives along with the linear and scalar operations. The
comparison acts on the coordinate language using the prescribed charts.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

variable (V : VertexSignatures) (v : Fin V.vertexCount)

/-- The coefficient and module operations present in the polynomial
realization. Fixed chart readings belong to the enriched Law language. -/
inductive PartILinearBuiltin (k : Type u)
  | vectorZero (s : V.SortAt v)
  | vectorAdd (s : V.SortAt v)
  | vectorSmul (s : V.SortAt v)
  | scalarConstant (a : k)
  | scalarParameter (i : Fin V.parameterCount) (declared : V.parameterAt v i)
  | scalarAdd
  | scalarMul

/-- Include the preserved linear and scalar operations into the enriched signature. -/
def PartILinearBuiltin.toEnriched {V : VertexSignatures} {v : Fin V.vertexCount} {k : Type u} :
    V.PartILinearBuiltin v k → V.PartIBuiltin v k
  | .vectorZero s => .vectorZero s
  | .vectorAdd s => .vectorAdd s
  | .vectorSmul s => .vectorSmul s
  | .scalarConstant a => .scalarConstant a
  | .scalarParameter i present => .scalarParameter i present
  | .scalarAdd => .scalarAdd
  | .scalarMul => .scalarMul

/-- The original operations and quantities, together with their linear and coefficient structure. -/
def partIPrimitiveSignature (k : Type u) : SHIGURE.Signature.{u} where
  SortType := V.PartISort v
  Total := V.PartILinearBuiltin v k ⊕ {p : V.PrimitiveAt v // V.kind p.val = false}
  Rel := PEmpty
  Partial := PEmpty
  Quantity := ULift.{u} {p : V.PrimitiveAt v // V.kind p.val = true}
  totalArity
    | .inl b => V.partIBuiltinArity v b.toEnriched
    | .inr p => V.partIPrimitiveArity v p.val
  relInputs r := r.elim
  partialArity p := p.elim
  quantityArity p := V.partIPrimitiveArity v p.down.val

/-- Restrict an actual Part I structure, including an interpretation pullback,
to the original operations, quantities, and linear and coefficient structure. -/
def partIPrimitiveReduct {k : Type u} (A : SHIGURE.Structure (V.partISignature v k)) :
    SHIGURE.Structure (V.partIPrimitiveSignature v k) where
  carrier := A.carrier
  total
    | .inl b => A.total (.inl b.toEnriched)
    | .inr p => A.total (.inr p)
  relation r := r.elim
  partialDomain p := p.elim
  partialValue p := p.elim
  quantity := A.quantity

variable {V v} {k R T : Type u} [CommRing k] [CommRing R] [CommRing T] [Algebra R T]

/-- Original state components, with the retained coefficient sort sent identically. -/
def partIState (g : Fin V.generatorCount) (A : SemanticData V.signature R) :
    (s : V.PartISort (V.source g)) → V.partICarrier (V.source g) T s →
      V.partICarrier (V.target g) T (partISortMap g s)
  | none => id
  | some s => ((V.component g s.down).natural A).run

namespace Declarations
variable (L : Declarations V k) (g : Fin V.generatorCount) (c : k →+* R)
variable (A : SemanticObject L.presentation c)

/-- The original preservation row computes the target value on the tuple transported by the candidate state. -/
theorem partIState_value (p : V.PrimitiveAt (V.source g))
    (x : Assignment (V.partICarrier (V.source g) T) (V.partIPrimitiveArity _ p).inputs) :
    (L.partIPrimitiveReplacement g p).totalValue (partIStructure c A.val)
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
      partIState g A.val (V.partIPrimitiveOutput _ p) (partIPrimitiveValue A.val p x) := by
  rw [L.partIPrimitiveReplacement_value]
  let Γ := V.partIPrimitiveInput (V.source g) p
  let y := x.map (partIState (T := T) g A.val)
  have inputs : partIInputs (Γ := fun z => V.onSort g (V.sourceInput ⟨g,p⟩ z)) (cast (congrArg (Assignment (V.partICarrier (V.target g) T))
      (finContext_map (partISortMap g) Γ)) (y.mapSorts (partISortMap g))) =
      fun i => ((V.component g (V.sourceInput ⟨g,p⟩ i)).natural A.val).run
        (x (finVar Γ i)) := by
    funext i
    exact finContext_map_apply (partISortMap g) Γ y i
  rw [inputs]
  let a : V.signature.InputCoordinate p.val → T := fun z => x (finVar Γ z.1) z.2
  exact (((L.semantic_iff c A.val).mp A.property).1.preservation ⟨g,p⟩ T a).symm

private theorem partILinearState_value (charts : L.PartIChartTranslation g)
    (b : V.PartILinearBuiltin (V.source g) k)
    (x : Assignment (V.partICarrier (V.source g) T) (V.partIBuiltinArity _ b.toEnriched).inputs) :
    (L.partIBuiltinReplacement g charts b.toEnriched).totalValue (partIStructure c A.val)
      ((x.map (partIState g A.val)).mapSorts (partISortMap g)) =
      partIState g A.val (V.partIBuiltinArity _ b.toEnriched).output (partIBuiltinValue c A.val b.toEnriched x) := by
  cases b with
  | vectorZero s => exact (map_zero ((V.component g s).natural A.val).run).symm
  | vectorAdd s =>
    let H := ((V.component g s).natural A.val).run (S := T)
    exact (H.map_add (x .here) (x (.there .here))).symm
  | vectorSmul s =>
    let H := ((V.component g s).natural A.val).run (S := T)
    exact (H.map_smul (x .here) (x (.there .here))).symm
  | scalarConstant _ => rfl
  | scalarParameter i present =>
    have h := ((L.semantic_iff c A.val).mp A.property).1.parameters ⟨g, ⟨i, present⟩⟩ T
    let e := (x.map (partIState g A.val)).mapSorts (partISortMap g)
    change (L.parameterTranslation ⟨g, ⟨i, present⟩⟩).totalValue (partIStructure c A.val) e =
      algebraMap R T (A.val.parameter i)
    rw [Assignment.eq_empty e]
    exact h.symm
  | scalarAdd => rfl
  | scalarMul => rfl

private theorem evaluates_of_totalValue_eq {sig : SHIGURE.Signature.{u}} [IsEmpty sig.Partial]
    {Γ : List sig.SortType} {s : sig.SortType} {t : SHIGURE.Term sig Γ s}
    {B : SHIGURE.Structure sig} {x : Assignment B.carrier Γ} {y : B.carrier s}
    (value : t.totalValue B x = y) : t.Evaluates B x y :=
  value ▸ t.evaluates_totalValue B x

/-- The generated state components are a genuine Part I structure map between
the original primitive reducts. The target reduct is taken after pulling back
the actual target model along the very same generator interpretation. -/
def partIPrimitiveStateMap (charts : L.PartIChartTranslation g)
    (p : L.PartIInterpretationDerivations g charts) :
    SHIGURE.StructureMap
      (V.partIPrimitiveReduct (V.source g) (L.partILocalModel c A (V.source g) T).obj)
      (V.partIPrimitiveReduct (V.source g) (L.partIGeneratorPullback g charts p c A T).obj) where
  onSort := partIState g A.val
  total_comm f x := by
    let B := (L.partIGeneratorPullback g charts p c A T).obj
    let C := (L.partILocalModel c A (V.target g) T).obj
    let y := x.map (partIState g A.val)
    cases f with
    | inl b =>
      let z := partIState g A.val (V.partIBuiltinArity _ b.toEnriched).output
        (partIBuiltinValue c A.val b.toEnriched x)
      change z = B.total (.inl b.toEnriched) y
      symm
      apply (B.graph_total_iff (.inl b.toEnriched) y z).mp
      apply ((L.partIInterpretation g charts p).pullback_graph_iff C
        (L.partILocalModel c A (V.target g) T).property (.total (.inl b.toEnriched)) y z).mpr
      change (L.partIBuiltinReplacement g charts b.toEnriched).Evaluates C
        (y.mapSorts (partISortMap g)) z
      exact evaluates_of_totalValue_eq (L.partILinearState_value g c A charts b x)
    | inr f =>
      let z := partIState g A.val (V.partIPrimitiveOutput _ f.val)
        (partIPrimitiveValue A.val f.val x)
      change z = B.total (.inr f) y
      symm
      apply (B.graph_total_iff (.inr f) y z).mp
      apply (L.partIGeneratorPullback_total_iff g charts p c A T f y z).mpr
      exact evaluates_of_totalValue_eq (L.partIState_value g c A f.val x)
  quantity_comm f x := by
    let B := (L.partIGeneratorPullback g charts p c A T).obj
    let y := x.map (partIState g A.val)
    let z := partIState g A.val (V.partIPrimitiveOutput _ f.down.val)
      (partIPrimitiveValue A.val f.down.val x)
    change z = B.quantity f y
    symm
    apply (B.graph_quantity_iff f y z).mp
    apply (L.partIGeneratorPullback_quantity_iff g charts p c A T f.down y z).mpr
    exact evaluates_of_totalValue_eq (L.partIState_value g c A f.down.val x)
  relation_mem r := r.elim
  partial_mem p := p.elim
  partial_comm p := p.elim

/-- The original fixed interpretation data for each generator. Admissibility
of a generated candidate is obtained from the usual assembly equations. -/
structure InterpretedDiagram where
  declarations : Declarations V k
  charts : ∀ g, declarations.PartIChartTranslation g
  derivations : ∀ g, declarations.PartIInterpretationDerivations g (charts g)
  /-- At each defining relation of the fixed indexing category, the two
  composed translations are mutually derivable in the original vertex theories. -/
  theoryRelations : RespectsTheoryRelations declarations.partILocalTheory
    (fun g => declarations.partIInterpretation g (charts g) (derivations g)) declarations.relation

namespace InterpretedDiagram

variable (I : InterpretedDiagram (V := V) (k := k)) (g : Fin V.generatorCount) (c : k →+* R)

/-- A candidate of the very same polynomial rule presentation has its original
Part I state morphism into the genuine interpreted pullback. -/
def actualStateMap (x : SyntaxGroupoid (PolynomialRules.presentation I.declarations.presentation c))
    (T : Type u) [CommRing T] [Algebra R T] :
    let A := (PolynomialRules.actualEvaluation I.declarations.presentation c).obj x
    SHIGURE.StructureMap
      (V.partIPrimitiveReduct (V.source g) (I.declarations.partILocalModel c A (V.source g) T).obj)
      (V.partIPrimitiveReduct (V.source g)
        (I.declarations.partIGeneratorPullback g (I.charts g) (I.derivations g) c A T).obj) :=
  I.declarations.partIPrimitiveStateMap g c
    ((PolynomialRules.actualEvaluation I.declarations.presentation c).obj x) (I.charts g) (I.derivations g)

end InterpretedDiagram
end Declarations
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
