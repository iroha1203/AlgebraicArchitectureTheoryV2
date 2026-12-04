import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCanonicalChartTranslation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateChartTermSupport

/-! # The canonical generator retains the authored operation language -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts

open SHIGURE

variable {V : VertexSignatures} {k : Type u} [CommRing k]
variable (L : WithAuthoredCharts V k) (g : Fin V.generatorCount)

private theorem sharedAtTarget (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared) :
    (V.sortOwner (V.onSort g s).val).Shared :=
  (V.onShared g s h).symm ▸ h

private theorem sharedRead_support (s : V.SortAt (V.source g)) (hs : (V.sortOwner s.val).Shared)
    (j : Fin (V.rank s.val)) :
    L.charts.declared.supports (sharedRead (k := k) g s hs j) := by
  refine ⟨Or.inl (sharedAtTarget g s hs), ?_⟩
  intro _ i
  cases i with
  | here => trivial
  | there i => nomatch i

private theorem sharedAssemble_support (s : V.SortAt (V.source g)) (hs : (V.sortOwner s.val).Shared) :
    L.charts.declared.supports (sharedAssemble (k := k) g s hs) := by
  let source : Fin (V.rank s.val) → V.PartISort (V.source g) := fun _ => none
  let target : Fin (V.rank (V.onSort g s).val) → V.PartISort (V.target g) := fun _ => none
  let args (j : Fin (V.rank (V.onSort g s).val)) :
      SHIGURE.Term (V.partISignature (V.target g) k)
        ((finContext source).map (partISortMap g)) (target j) :=
    .var ((finVar source (Fin.cast (sharedRank g s hs) j)).mapSorts (partISortMap g))
  refine ⟨Or.inl (sharedAtTarget g s hs), ?_⟩
  change ∀ {t} (i : Var (finContext target) t),
    L.charts.declared.supports (finAssignment target args i)
  exact L.charts.declared.supports_finAssignment target args (fun _ => True.intro)

private theorem binaryVariables_support {Γ : List (V.PartISort (V.target g))} {a b}
    (i : Var Γ a) (j : Var Γ b) :
    ∀ {s} (q : Var [a, b] s), L.charts.declared.supports
      (Assignment.cons (.var i : SHIGURE.Term (V.partISignature (V.target g) k) Γ a)
        (.cons (.var j) .empty) q) := by
  intro _ q
  cases q with
  | here => trivial
  | there q =>
    cases q with
    | here => trivial
    | there q => nomatch q

private theorem builtin_support
    (chartSupport : L.charts.Support)
    (parameterSupport : ∀ i : V.ParameterIndex, L.charts.declared.supports (L.base.parameterTranslation i))
    (lawCharts : L.base.PartIChartTranslation g)
    (b : V.PartIBuiltin (V.source g) k)
    (h : L.charts.declared.includesOperation (.total (.inl b))) :
    L.charts.declared.supports (L.base.partIBuiltinReplacement g (L.canonicalCharts g lawCharts) b) := by
  classical
  cases b with
  | vectorZero _ => exact ⟨True.intro, fun i => nomatch i⟩
  | vectorAdd _ => exact ⟨True.intro, L.binaryVariables_support g .here (.there .here)⟩
  | vectorSmul _ => exact ⟨True.intro, L.binaryVariables_support g .here (.there .here)⟩
  | scalarConstant _ => exact ⟨True.intro, fun i => nomatch i⟩
  | scalarParameter i present => exact parameterSupport ⟨g, ⟨i, present⟩⟩
  | scalarAdd => exact ⟨True.intro, L.binaryVariables_support g .here (.there .here)⟩
  | scalarMul => exact ⟨True.intro, L.binaryVariables_support g .here (.there .here)⟩
  | coordinate s fixed j =>
    change L.charts.declared.supports ((L.canonicalCharts g lawCharts).coordinate s fixed j)
    by_cases shared : (V.sortOwner s.val).Shared
    · simpa only [canonicalCharts, dif_pos shared] using L.sharedRead_support g s shared j
    · have authored : L.charts.declared.authored (.inl ⟨⟨s, fixed⟩, j⟩) := h.resolve_left shared
      simpa only [canonicalCharts, dif_neg shared, dif_pos authored] using chartSupport.read g ⟨s, fixed⟩ j authored
  | vectorOfCoordinates s fixed =>
    change L.charts.declared.supports ((L.canonicalCharts g lawCharts).vectorOfCoordinates s fixed)
    by_cases shared : (V.sortOwner s.val).Shared
    · simpa only [canonicalCharts, dif_pos shared] using L.sharedAssemble_support g s shared
    · have authored : L.charts.declared.authored (.inr ⟨s, fixed⟩) := h.resolve_left shared
      have preserved := L.charts.declared.supports_castContext (assembleContext_eq g s).symm _
        (chartSupport.assemble g ⟨s, fixed⟩ authored)
      simpa only [canonicalCharts, dif_neg shared, dif_pos authored] using preserved

/-- The actual generator interpretation is closed on the original primitive
and chart operation support. -/
theorem generatorClosed
    (chartSupport : L.charts.Support)
    (parameterSupport : ∀ i : V.ParameterIndex, L.charts.declared.supports (L.base.parameterTranslation i))
    (primitiveSupport : ∀ i : V.PreservationIndex, L.charts.declared.supports (L.base.translation i).toPartI)
    (lawCharts : L.base.PartIChartTranslation g)
    (p : L.GeneratorDerivations g lawCharts) :
    L.charts.declared.Closed (L.generatorInterpretation g lawCharts p).translation := by
  have primitive (f : V.PrimitiveAt (V.source g)) :
      L.charts.declared.supports (L.base.partIPrimitiveReplacement g f) :=
    L.charts.declared.supports_castContext
      (finContext_map (partISortMap g) (V.partIPrimitiveInput _ f)).symm
      (L.base.translation ⟨g, f⟩).toPartI (primitiveSupport ⟨g, f⟩)
  intro op allowed
  cases op with
  | total f =>
    cases f with
    | inl b => exact L.builtin_support g chartSupport parameterSupport lawCharts b allowed
    | inr f => exact primitive f.val
  | quantity f => exact primitive f.down.val
  | partialOp op => exact op.elim

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts
