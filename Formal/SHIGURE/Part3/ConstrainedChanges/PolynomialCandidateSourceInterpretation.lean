import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateSourceModels
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalChartTranslation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartTermSupport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTheoryRelations

/-! # Actual interpretations of the original named theories

Every generator uses the written replacements of original declared names.
A coordinate used only to compile a Law never needs a replacement or a
derivation. Native scalar components are genuine original quantity names.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource

open SHIGURE Declarations.WithAuthoredCharts

variable {V : VertexSignatures} {k : Type u} [CommRing k]
variable {S : NamedSource V k}

/-- The original scalar component replacements share the same named
signature as the primitive and parameter terms of the fixed input. -/
structure GeneratorTerms (S : NamedSource V k) where
  native (g : Fin V.generatorCount) (q : V.NativeComponentAt S.geometry.native (V.source g)) :
    SHIGURE.Term (S.namedTheory (V.target g)).signature
      (finContext (fun i => partISortMap g (V.partIPrimitiveInput (V.source g) q.primitive i))) none

namespace GeneratorTerms

variable (G : S.GeneratorTerms)
variable (g : Fin V.generatorCount)

private abbrev TargetTerm (Γ : List (V.PartISort (V.target g))) (s : V.PartISort (V.target g)) :=
  SHIGURE.Term (S.namedTheory (V.target g)).signature Γ s

private def builtin {Γ : List (V.PartISort (V.target g))} (b : V.PartIBuiltin (V.target g) k)
    (named : S.charts.declared.includesOperation (Operation.total (Sum.inl b)))
    (args : Assignment (TargetTerm (S := S) g Γ) (V.partIBuiltinArity _ b).inputs) :
    TargetTerm (S := S) g Γ (V.partIBuiltinArity _ b).output :=
  SHIGURE.Term.app (sig := (S.namedTheory (V.target g)).signature)
    (Operation.total ⟨Sum.inl b, named⟩) (fun i => args i)

private theorem sharedAtTarget (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared) :
    (V.sortOwner (V.onSort g s).val).Shared :=
  (V.onShared g s h).symm ▸ h

private theorem sharedReadSupport (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared)
    (j : Fin (V.rank s.val)) :
    S.charts.declared.supports (sharedRead (k := k) g s h j) := by
  refine ⟨Or.inl (sharedAtTarget g s h), ?_⟩
  intro _ i
  cases i with
  | here => trivial
  | there i => nomatch i

private theorem sharedAssembleSupport (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared) :
    S.charts.declared.supports (sharedAssemble (k := k) g s h) := by
  let source : Fin (V.rank s.val) → V.PartISort (V.source g) := fun _ => none
  let target : Fin (V.rank (V.onSort g s).val) → V.PartISort (V.target g) := fun _ => none
  let args (j : Fin (V.rank (V.onSort g s).val)) :
      SHIGURE.Term (V.partISignature (V.target g) k)
        ((finContext source).map (partISortMap g)) (target j) :=
    .var ((finVar source (Fin.cast (sharedRank g s h) j)).mapSorts (partISortMap g))
  refine ⟨Or.inl (sharedAtTarget g s h), ?_⟩
  change ∀ {t} (i : Var (finContext target) t),
    S.charts.declared.supports (finAssignment target args i)
  exact S.charts.declared.supports_finAssignment target args (fun _ => True.intro)

/-- Translate an original chart readout by the actual shared or authored
term in the named target language. -/
def readReplacement (s : V.SortAt (V.source g)) (fixed : V.signature.fixedSort s.val)
    (j : Fin (V.rank s.val)) (named : S.charts.declared.includes (.inl ⟨⟨s, fixed⟩, j⟩)) :
    TargetTerm (S := S) g [V.vectorSort (V.target g) (V.onSort g s)] none := by
  classical
  by_cases shared : (V.sortOwner s.val).Shared
  · exact selectNamedTerm (sharedRead (k := k) g s shared j) (sharedReadSupport (S := S) g s shared j)
  · let authored := named.resolve_left shared
    exact S.charts.read g ⟨s, fixed⟩ j authored

/-- Translate an original chart assembly by its shared or authored term,
retaining the original finite coefficient context. -/
def assembleReplacement (s : V.SortAt (V.source g)) (fixed : V.signature.fixedSort s.val)
    (named : S.charts.declared.includes (.inr ⟨s, fixed⟩)) :
    TargetTerm (S := S) g
      ((V.partIBuiltinArity _ (.vectorOfCoordinates s fixed : V.PartIBuiltin (V.source g) k)).inputs.map
        (partISortMap g)) (V.vectorSort (V.target g) (V.onSort g s)) := by
  classical
  by_cases shared : (V.sortOwner s.val).Shared
  · exact selectNamedTerm (sharedAssemble (k := k) g s shared) (sharedAssembleSupport (S := S) g s shared)
  · let authored := named.resolve_left shared
    exact (S.charts.assemble g ⟨s, fixed⟩ authored).castContext (assembleContext_eq g s).symm

/-- Original linear, scalar, parameter and declared chart replacements,
typed in the actual named target theory. -/
def builtinReplacement :
    (b : V.PartIBuiltin (V.source g) k) →
    S.charts.declared.includesOperation (Operation.total (Sum.inl b)) →
    TargetTerm (S := S) g ((V.partIBuiltinArity _ b).inputs.map (partISortMap g))
      (partISortMap g (V.partIBuiltinArity _ b).output)
  | .vectorZero s, _ => builtin (S := S) g (.vectorZero (V.onSort g s)) trivial .empty
  | .vectorAdd s, _ => builtin (S := S) g (.vectorAdd (V.onSort g s)) trivial
      (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .vectorSmul s, _ => builtin (S := S) g (.vectorSmul (V.onSort g s)) trivial
      (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .scalarConstant a, _ => builtin (S := S) g (.scalarConstant a) trivial .empty
  | .scalarParameter i present, _ =>
    S.replacements.parameter ⟨g, ⟨i, present⟩⟩
  | .scalarAdd, _ => builtin (S := S) g .scalarAdd trivial (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .scalarMul, _ => builtin (S := S) g .scalarMul trivial (.cons (.var .here) (.cons (.var (.there .here)) .empty))
  | .coordinate s fixed j, named => readReplacement (S := S) g s fixed j named
  | .vectorOfCoordinates s fixed, named => assembleReplacement (S := S) g s fixed named

/-- The actual original primitive replacement, preserving its typed finite
context and any original strict bindings. -/
def primitiveReplacement (p : V.PrimitiveAt (V.source g)) :
    TargetTerm (S := S) g ((V.partIPrimitiveArity _ p).inputs.map (partISortMap g))
      (partISortMap g (V.partIPrimitiveArity _ p).output) :=
  (S.replacements.primitive ⟨g,p⟩).castContext
    (finContext_map (partISortMap g) (V.partIPrimitiveInput _ p)).symm

/-- The exact substitution for every original declared name. -/
def translation : SHIGURE.Translation (S.namedTheory (V.source g)).signature
    (S.namedTheory (V.target g)).signature (partISortMap g) where
  operation
    | .total ⟨.inl b, named⟩ => builtinReplacement (S := S) g b named
    | .total ⟨.inr p, _⟩ => primitiveReplacement (S := S) g p.val
    | .quantity (.inl p) => primitiveReplacement (S := S) g p.down.val
    | .quantity (.inr q) => (G.native g q).castContext
      (finContext_map (partISortMap g) (V.partIPrimitiveInput _ q.primitive)).symm
    | .partialOp p => p.elim
  relation r := r.elim
  partialDomain p := p.elim

/-- Definition 1.9 derivations over precisely the named source and target
theories. No coordinate-only symbol or Law enters these proof obligations. -/
structure Derivations where
  total (p : (S.namedTheory (V.source g)).signature.Total) :
    SHIGURE.Derivation (S.namedTheory (V.target g)) .truth ((G.translation g).operation (.total p)).defined
  quantity (p : (S.namedTheory (V.source g)).signature.Quantity) :
    SHIGURE.Derivation (S.namedTheory (V.target g)) .truth ((G.translation g).operation (.quantity p)).defined
  law (i : (S.namedTheory (V.source g)).LawName) :
    SHIGURE.Derivation (S.namedTheory (V.target g))
      ((G.translation g).formula ((S.namedTheory (V.source g)).law i).input)
      ((G.translation g).formula ((S.namedTheory (V.source g)).law i).conclusion)

/-- The original named replacement terms and their actual derivations make a
Part I interpretation with a genuine pullback on all named models. -/
def interpretation (d : G.Derivations g) :
    SHIGURE.Interpretation (S.namedTheory (V.source g)) (S.namedTheory (V.target g)) where
  onSort := partISortMap g
  translation := G.translation g
  total := d.total
  quantity := d.quantity
  partialDefined p := p.elim
  definedPartial p := p.elim
  preserves := d.law

end GeneratorTerms

/-- The relation evidence concerns the genuine original interpretations,
before any candidate state maps or coefficient ring is chosen. -/
structure Interpreted (S : NamedSource V k) where
  generator : S.GeneratorTerms
  derivations (g : Fin V.generatorCount) : generator.Derivations g
  theoryRelations : RespectsTheoryRelations S.namedTheory
    (fun g => generator.interpretation g (derivations g)) S.geometry.relation

namespace Interpreted

variable (I : S.Interpreted)

/-- Compose the actual original substitutions and derivations along a word. -/
def wordInterpretation {a b : Fin V.vertexCount} (p : V.Word a b) :
    SHIGURE.Interpretation (S.namedTheory a) (S.namedTheory b) :=
  composeInterpretation S.namedTheory (fun g => I.generator.interpretation g (I.derivations g)) p

end Interpreted
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource
