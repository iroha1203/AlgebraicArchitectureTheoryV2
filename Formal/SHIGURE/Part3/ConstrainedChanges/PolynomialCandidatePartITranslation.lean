import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartILaws

/-! # Genuine Part I interpretations of fixed polynomial translations

Definition 1.9 supplies derivations in the original target theory. The
translation of every declared primitive is computed from the same typed term
as its preservation row. Choices for the built-in language and the derivations
associated with the resulting term translation are inputs of the interpretation.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- Extend the original map on sorts by the identity of the coefficient sort. -/
def partISortMap (g : Fin V.generatorCount) :
    PartISort.{u} V (V.source g) → PartISort.{u} V (V.target g)
  | none => none
  | some s => some ⟨V.onSort g s.down⟩

namespace Declarations

variable (L : Declarations V k) (g : Fin V.generatorCount)

private abbrev SourceTheory := L.partILocalTheory (V.source g)
private abbrev TargetTheory := L.partILocalTheory (V.target g)

/-- The extra chart operations of the enriched Law language may use the
specified interpretation of the coefficient chart. Linear and scalar
operations already have their canonical translations. -/
structure PartIChartTranslation where
  coordinate (s : V.SortAt (V.source g)) (fixed : V.signature.fixedSort s.val)
      (j : Fin (V.rank s.val)) :
    SHIGURE.Term (L.TargetTheory g).signature
      ((V.partIBuiltinArity _ (.coordinate s fixed j : V.PartIBuiltin _ k)).inputs.map (partISortMap g)) none
  vectorOfCoordinates (s : V.SortAt (V.source g)) (fixed : V.signature.fixedSort s.val) :
    SHIGURE.Term (L.TargetTheory g).signature
      ((V.partIBuiltinArity _ (.vectorOfCoordinates s fixed : V.PartIBuiltin _ k)).inputs.map (partISortMap g))
      (V.vectorSort _ (V.onSort g s))

/-- The fixed translation for the linear and scalar structure is canonical.
Chart expression replacements are part of the original interpretation input. -/
def partIBuiltinReplacement (charts : L.PartIChartTranslation g) :
    (b : V.PartIBuiltin (V.source g) k) →
      SHIGURE.Term (V.partISignature (V.target g) k)
        ((V.partIBuiltinArity _ b).inputs.map (partISortMap g))
        (partISortMap g (V.partIBuiltinArity _ b).output)
  | .vectorZero s => partIApplyBuiltin (.vectorZero (V.onSort g s)) .empty
  | .vectorAdd s => partIApplyBuiltin (.vectorAdd (V.onSort g s))
      (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .vectorSmul s => partIApplyBuiltin (.vectorSmul (V.onSort g s))
      (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .scalarConstant a => partIApplyBuiltin (.scalarConstant a) .empty
  | .scalarParameter i present => L.parameterTranslation ⟨g, ⟨i, present⟩⟩
  | .scalarAdd => partIApplyBuiltin .scalarAdd (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .scalarMul => partIApplyBuiltin .scalarMul (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .coordinate s fixed j => charts.coordinate s fixed j
  | .vectorOfCoordinates s fixed => charts.vectorOfCoordinates s fixed

/-- Translation of an original primitive uses the given polynomial term.
The casts only identify the two ordered contexts of translated inputs. -/
def partIPrimitiveReplacement (p : V.PrimitiveAt (V.source g)) :
    SHIGURE.Term (V.partISignature (V.target g) k)
      ((V.partIPrimitiveArity _ p).inputs.map (partISortMap g))
      (partISortMap g (V.partIPrimitiveArity _ p).output) :=
  (L.translation ⟨g,p⟩).toPartI.castContext
    (finContext_map (partISortMap g) (V.partIPrimitiveInput _ p)).symm

private def defined_castContext {P : SHIGURE.Theory.{u}}
    {Γ Δ : List P.signature.SortType} {s : P.signature.SortType} (same : Γ = Δ)
    (t : SHIGURE.Term P.signature Γ s) (proof : SHIGURE.Derivation P .truth t.defined) :
    SHIGURE.Derivation P .truth (t.castContext same).defined := by
  cases same
  exact proof

/-- Retype the supplied original totality derivation along exactly the
context identification used by the interpretation. -/
def partIPrimitiveReplacement_defined (p : V.PrimitiveAt (V.source g))
    (proof : SHIGURE.Derivation (L.TargetTheory g) .truth (L.translation ⟨g,p⟩).toPartI.defined) :
    SHIGURE.Derivation (L.TargetTheory g) .truth (L.partIPrimitiveReplacement g p).defined := by
  unfold partIPrimitiveReplacement
  exact defined_castContext (P := L.TargetTheory g)
    (finContext_map (partISortMap g) (V.partIPrimitiveInput _ p)).symm
    (L.translation ⟨g,p⟩).toPartI proof

private theorem totalValue_castContext {sig : SHIGURE.Signature.{u}} [IsEmpty sig.Partial]
    {Γ Δ : List sig.SortType} {s : sig.SortType} (same : Γ = Δ)
    (t : SHIGURE.Term sig Γ s) (B : SHIGURE.Structure sig) (e : Assignment B.carrier Δ) :
    (t.castContext same).totalValue B e =
      t.totalValue B (cast (congrArg (Assignment B.carrier) same.symm) e) := by
  cases same
  rfl

/-- Retyping the context in Part I has no effect on the polynomial value of
the original replacement expression at corresponding inputs. -/
theorem partIPrimitiveReplacement_value (p : V.PrimitiveAt (V.source g))
    (c : k →+* R) (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T]
    (e : Assignment (V.partICarrier (V.target g) T)
      ((V.partIPrimitiveArity _ p).inputs.map (partISortMap g))) :
    (L.partIPrimitiveReplacement g p).totalValue (partIStructure (T := T) c A) e =
      (L.translation ⟨g,p⟩).value c A
        (partIInputs (Γ := fun z => V.onSort g (V.sourceInput ⟨g,p⟩ z)) (cast
        (congrArg (Assignment (V.partICarrier (V.target g) T))
          (finContext_map (partISortMap g) (V.partIPrimitiveInput _ p))) e)) := by
  have castValue := totalValue_castContext
    (finContext_map (partISortMap g) (V.partIPrimitiveInput _ p)).symm
    (L.translation ⟨g,p⟩).toPartI (partIStructure (T := T) c A) e
  exact castValue.trans ((L.translation ⟨g,p⟩).toPartI_value c A _)

/-- The actual Part I translation evaluates each primitive by the term used
by the same generator in the polynomial assembly presentation. -/
def partITranslation (charts : L.PartIChartTranslation g) :
    SHIGURE.Translation (L.SourceTheory g).signature (L.TargetTheory g).signature (partISortMap g) where
  operation
    | .total (.inl b) => L.partIBuiltinReplacement g charts b
    | .total (.inr p) => L.partIPrimitiveReplacement g p.val
    | .quantity p => L.partIPrimitiveReplacement g p.down.val
    | .partialOp p => p.elim
  relation r := r.elim
  partialDomain p := p.elim

/-- Definition 1.9 requires the actual derivation for each Law in the source
theory. This includes retyped ordinary scalar and native occurrences selected
from the original assembly data by their vertex support. -/
structure PartIInterpretationDerivations (charts : L.PartIChartTranslation g) where
  total (p : (L.SourceTheory g).signature.Total) :
    SHIGURE.Derivation (L.TargetTheory g) .truth
      ((L.partITranslation g charts).operation (.total p)).defined
  quantity (p : (L.SourceTheory g).signature.Quantity) :
    SHIGURE.Derivation (L.TargetTheory g) .truth
      ((L.partITranslation g charts).operation (.quantity p)).defined
  law (n : (L.SourceTheory g).LawName) :
    SHIGURE.Derivation (L.TargetTheory g)
      ((L.partITranslation g charts).formula ((L.SourceTheory g).law n).input)
      ((L.partITranslation g charts).formula ((L.SourceTheory g).law n).conclusion)

/-- The translated operation terms and derivations give an actual Part I
interpretation of the generator. The derivations are syntactic proof data
to which Part I soundness applies on every model. -/
def partIInterpretation (charts : L.PartIChartTranslation g)
    (p : L.PartIInterpretationDerivations g charts) :
    SHIGURE.Interpretation (L.SourceTheory g) (L.TargetTheory g) where
  onSort := partISortMap g
  translation := L.partITranslation g charts
  total := p.total
  quantity := p.quantity
  partialDefined p := p.elim
  definedPartial p := p.elim
  preserves := p.law

/-- Apply the original Part I pullback to the actual candidate target model.
The input derivations prove the source Laws before any state map is used. -/
def partIGeneratorPullback (charts : L.PartIChartTranslation g)
    (p : L.PartIInterpretationDerivations g charts) (c : k →+* R)
    (A : SemanticObject L.presentation c) (T : Type u) [CommRing T] [Algebra R T] :
    SHIGURE.Model (L.SourceTheory g) :=
  (L.partIInterpretation g charts p).pullbackModel (L.partILocalModel c A (V.target g) T)

/-- The graph of a pulled-back ordinary primitive is the graph of its very
own assembly translation on the target candidate. -/
theorem partIGeneratorPullback_total_iff (charts : L.PartIChartTranslation g)
    (p : L.PartIInterpretationDerivations g charts) (c : k →+* R)
    (A : SemanticObject L.presentation c) (T : Type u) [CommRing T] [Algebra R T]
    (f : {f : V.PrimitiveAt (V.source g) // V.kind f.val = false})
    (xs : Assignment (L.partIGeneratorPullback g charts p c A T).obj.carrier
      (V.partIPrimitiveArity _ f.val).inputs)
    (y : (L.partIGeneratorPullback g charts p c A T).obj.carrier
      (V.partIPrimitiveArity _ f.val).output) :
    (L.partIGeneratorPullback g charts p c A T).obj.Graph (.total (.inr f)) xs y ↔
      (L.partIPrimitiveReplacement g f.val).Evaluates
        (L.partILocalModel c A (V.target g) T).obj
        (xs.mapSorts (X := V.partICarrier (V.target g) T) (partISortMap g)) y :=
  (L.partIInterpretation g charts p).pullback_graph_iff _
    (L.partILocalModel c A (V.target g) T).property (.total (.inr f)) xs y

/-- The graph correspondence also uses the actual marked quantity symbol
when the original primitive carries that tag. -/
theorem partIGeneratorPullback_quantity_iff (charts : L.PartIChartTranslation g)
    (p : L.PartIInterpretationDerivations g charts) (c : k →+* R)
    (A : SemanticObject L.presentation c) (T : Type u) [CommRing T] [Algebra R T]
    (f : {f : V.PrimitiveAt (V.source g) // V.kind f.val = true})
    (xs : Assignment (L.partIGeneratorPullback g charts p c A T).obj.carrier
      (V.partIPrimitiveArity _ f.val).inputs)
    (y : (L.partIGeneratorPullback g charts p c A T).obj.carrier
      (V.partIPrimitiveArity _ f.val).output) :
    (L.partIGeneratorPullback g charts p c A T).obj.Graph (.quantity ⟨f⟩) xs y ↔
      (L.partIPrimitiveReplacement g f.val).Evaluates
        (L.partILocalModel c A (V.target g) T).obj
        (xs.mapSorts (X := V.partICarrier (V.target g) T) (partISortMap g)) y :=
  (L.partIInterpretation g charts p).pullback_graph_iff _
    (L.partILocalModel c A (V.target g) T).property (.quantity ⟨f⟩) xs y

/-- Every candidate of the actual rule system has the same Part I pullback
along the declared generator interpretation. -/
def actual_partIGeneratorPullback (charts : L.PartIChartTranslation g)
    (p : L.PartIInterpretationDerivations g charts) (c : k →+* R)
    (x : SyntaxGroupoid (PolynomialRules.presentation L.presentation c))
    (T : Type u) [CommRing T] [Algebra R T] : SHIGURE.Model (L.SourceTheory g) :=
  L.partIGeneratorPullback g charts p c ((PolynomialRules.actualEvaluation L.presentation c).obj x) T

end Declarations
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
