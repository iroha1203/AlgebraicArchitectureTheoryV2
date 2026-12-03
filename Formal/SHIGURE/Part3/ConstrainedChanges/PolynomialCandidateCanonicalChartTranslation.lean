import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompleteChartPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartITranslation

/-! # Canonical shared operations and original authored chart replacements -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts

open SHIGURE

variable {V : VertexSignatures} {k : Type u} [CommRing k]
variable (L : WithAuthoredCharts V k) (g : Fin V.generatorCount)

private abbrev scalarContext (v : Fin V.vertexCount) (n : ℕ) : Fin n → V.PartISort v :=
  fun _ => none

/-- The translated argument sort of a shared chart retains its original rank. -/
theorem sharedRank (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared) :
    V.rank (V.onSort g s).val = V.rank s.val :=
  congrArg V.rank (V.onShared g s h)

private theorem targetShared (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared) :
    (V.sortOwner (V.onSort g s).val).Shared := by
  rw [V.onShared g s h]
  exact h

/-- A shared chart reads the same coordinate after retyping its original sort. -/
def sharedRead (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared)
    (j : Fin (V.rank s.val)) :
    SHIGURE.Term (V.partISignature (V.target g) k)
      [V.vectorSort (V.target g) (V.onSort g s)] none :=
  partIApplyBuiltin (.coordinate (V.onSort g s) (V.shared_is_fixed _ (targetShared g s h))
    (Fin.cast (sharedRank g s h).symm j)) (.cons (.var .here) .empty)

/-- A shared chart assembles its original coefficient variables in their
original order, using the same rank identification as the readout. -/
def sharedAssemble (s : V.SortAt (V.source g)) (h : (V.sortOwner s.val).Shared) :
    SHIGURE.Term (V.partISignature (V.target g) k)
      ((finContext (scalarContext (V.source g) (V.rank s.val))).map (partISortMap g))
      (V.vectorSort (V.target g) (V.onSort g s)) :=
  let source := scalarContext (V.source g) (V.rank s.val)
  let target := scalarContext (V.target g) (V.rank (V.onSort g s).val)
  partIApplyBuiltin (.vectorOfCoordinates (V.onSort g s) (V.shared_is_fixed _ (targetShared g s h)))
    (finAssignment target (fun j => .var ((finVar source (Fin.cast (sharedRank g s h) j)).mapSorts (partISortMap g))))

/-- Assembly's coefficient-only context is unchanged by the original sort map. -/
theorem assembleContext_eq (s : V.SortAt (V.source g)) :
    (finContext (scalarContext (V.source g) (V.rank s.val))).map (partISortMap g) =
      finContext (scalarContext (V.target g) (V.rank s.val)) :=
  finContext_map (partISortMap g) (scalarContext (V.source g) (V.rank s.val))

/-- Interpret shared charts canonically and authored private chart operations
by their very own original replacement terms. The remaining built-ins are
available to translate Law-only expressions. -/
def canonicalCharts (lawCharts : L.base.PartIChartTranslation g) :
    L.base.PartIChartTranslation g := by
  classical
  exact {
    coordinate := fun s h j =>
      if shared : (V.sortOwner s.val).Shared then sharedRead g s shared j
      else if authored : L.charts.declared.authored (.inl ⟨⟨s, h⟩, j⟩) then
        L.charts.read g ⟨s, h⟩ j authored
      else lawCharts.coordinate s h j
    vectorOfCoordinates := fun s h =>
      if shared : (V.sortOwner s.val).Shared then sharedAssemble g s shared
      else if authored : L.charts.declared.authored (.inr ⟨s, h⟩) then
        (L.charts.assemble g ⟨s, h⟩ authored).castContext (assembleContext_eq g s).symm
      else lawCharts.vectorOfCoordinates s h }

/-- The generator has genuine Part I proof data for the canonical
translation of the original polynomial input. -/
abbrev GeneratorDerivations (lawCharts : L.base.PartIChartTranslation g) :=
  L.base.PartIInterpretationDerivations g (L.canonicalCharts g lawCharts)

/-- The original generator uses the canonical translation, including the
same terms supplying preservation rows for the authored chart operations. -/
def generatorInterpretation (lawCharts : L.base.PartIChartTranslation g)
    (p : L.GeneratorDerivations g lawCharts) :
    Interpretation (L.base.partILocalTheory (V.source g)) (L.base.partILocalTheory (V.target g)) :=
  L.base.partIInterpretation g (L.canonicalCharts g lawCharts) p

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.Declarations.WithAuthoredCharts
