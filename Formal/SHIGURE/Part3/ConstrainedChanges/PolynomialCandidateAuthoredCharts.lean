import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMixedTermRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTargetSquares

/-! # Chart operations of the original translation language

Shared charts follow their common declaration. Authored private
chart operations have their own translations. These translations use
shared charts, declared private chart operations and parameters declared
at the target vertex. A private chart used solely in a local Law does not add a
generator preservation condition.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {k : Type u}

/-- A chart fixed by candidate comparisons at an original vertex. -/
abbrev RetainedChart (V : VertexSignatures) (v : Fin V.vertexCount) :=
  {s : V.SortAt v // V.signature.fixedSort s.val}

/-- Original named chart operations distinguish each readout from assembly. -/
abbrev ChartName (V : VertexSignatures) (v : Fin V.vertexCount) :=
  (Σ s : V.RetainedChart v, Fin (V.rank s.val.val)) ⊕ V.RetainedChart v

/-- The original chart of an operation. -/
def ChartName.chart {v : Fin V.vertexCount} : V.ChartName v → V.RetainedChart v
  | .inl ⟨s, _⟩ => s
  | .inr s => s

/-- A set of authored chart declarations for each vertex. -/
abbrev ChartDeclarations (V : VertexSignatures) := ∀ v, V.ChartName v → Prop

/-- The private operations which carry independent original translations. -/
def ChartDeclarations.authored (declared : V.ChartDeclarations) {v : Fin V.vertexCount}
    (a : V.ChartName v) : Prop :=
  declared v a ∧ ¬ (V.sortOwner a.chart.val.val).Shared

/-- Shared operations need no additional authored declaration. -/
def ChartDeclarations.includes (declared : V.ChartDeclarations) {v : Fin V.vertexCount}
    (a : V.ChartName v) : Prop :=
  (V.sortOwner a.chart.val.val).Shared ∨ declared.authored a

/-- Check the chart support of an application in the actual Part I syntax. -/
def ChartDeclarations.includesOperation (declared : V.ChartDeclarations)
    {v : Fin V.vertexCount} : Operation (V.partISignature v k) → Prop
  | .total (.inl (.coordinate s h j)) => declared.includes (.inl ⟨⟨s, h⟩, j⟩)
  | .total (.inl (.vectorOfCoordinates s h)) => declared.includes (.inr ⟨s, h⟩)
  | _ => True

/-- Only operation symbols used in the term need to belong to its chart
language. The check follows the actual arguments and strict bindings. -/
def ChartDeclarations.supports (declared : V.ChartDeclarations) {v : Fin V.vertexCount} :
    ∀ {Γ s}, SHIGURE.Term (V.partISignature v k) Γ s → Prop
  | _, _, .var _ => True
  | _, _, .app op args => declared.includesOperation op ∧ ∀ {t} (i : Var op.arity.inputs t), declared.supports (args i)
  | _, _, .letBind init body => declared.supports init ∧ declared.supports body

private def parameterOperationAt {v : Fin V.vertexCount}
    (op : Operation (V.partISignature v k)) : Prop :=
  match op with
  | .total (.inl (.scalarParameter i _)) => V.parameterAt v i
  | _ => True

/-- Every parameter read in the original syntax belongs to the vertex.
This is checked before polynomial compilation can erase any occurrence. -/
def parametersSupported {v : Fin V.vertexCount} :
    ∀ {Γ s}, SHIGURE.Term (V.partISignature v k) Γ s → Prop
  | _, _, .var _ => True
  | _, _, .app op args => parameterOperationAt op ∧
      ∀ {t} (i : Var op.arity.inputs t), parametersSupported (args i)
  | _, _, .letBind init body => parametersSupported init ∧ parametersSupported body

/-- Parameter support follows from the vertex types of the original
parameter operations, including both subterms of strict bindings. -/
theorem parametersSupported_of_typed {v : Fin V.vertexCount} {Γ s}
    (t : SHIGURE.Term (V.partISignature v k) Γ s) : parametersSupported t := by
  induction t with
  | var i => trivial
  | app op args ih =>
    refine ⟨?_, fun i => ih i⟩
    cases op with
    | total f =>
      cases f with
      | inl b =>
        cases b <;> simp only [parameterOperationAt]
        case scalarParameter i declared => exact declared
      | inr p => trivial
    | quantity q => trivial
    | partialOp p => exact p.elim
  | letBind init body hi hb => exact ⟨hi, hb⟩

/-- Coefficient writing for the declared nonshared chart replacements. -/
structure AuthoredCharts (V : VertexSignatures) (k : Type u) where
  declared : V.ChartDeclarations
  read (g : Fin V.generatorCount) (s : V.RetainedChart (V.source g)) (j : Fin (V.rank s.val.val))
      (a : declared.authored (.inl ⟨s, j⟩)) :
    SHIGURE.Term (V.partISignature (V.target g) k) [V.vectorSort (V.target g) (V.onSort g s.val)] none
  assemble (g : Fin V.generatorCount) (s : V.RetainedChart (V.source g))
      (a : declared.authored (.inr s)) :
    SHIGURE.Term (V.partISignature (V.target g) k)
      (finContext (fun _ : Fin (V.rank s.val.val) => none))
      (V.vectorSort (V.target g) (V.onSort g s.val))

namespace AuthoredCharts

variable (C : V.AuthoredCharts k)

/-- Declaration support for directly interpreting old chart writing in the
legacy language. Compilation of original named syntax does not need it. -/
structure Support : Prop where
  read g s j a : C.declared.supports (C.read g s j a)
  assemble g s a : C.declared.supports (C.assemble g s a)

/-- An authored readout replacement has the parameter support of its typed
target syntax. -/
theorem read_parameters (g : Fin V.generatorCount) (s : V.RetainedChart (V.source g))
    (j : Fin (V.rank s.val.val)) (a : C.declared.authored (.inl ⟨s, j⟩)) :
    parametersSupported (C.read g s j a) :=
  parametersSupported_of_typed _

/-- An authored assembly replacement has the parameter support of its typed
target syntax. -/
theorem assemble_parameters (g : Fin V.generatorCount) (s : V.RetainedChart (V.source g))
    (a : C.declared.authored (.inr s)) : parametersSupported (C.assemble g s a) :=
  parametersSupported_of_typed _

/-- One operation for each original generator and authored source readout. -/
abbrev ReadIndex :=
  Σ g : Fin V.generatorCount, Σ s : V.RetainedChart (V.source g),
    {j : Fin (V.rank s.val.val) // C.declared.authored (.inl ⟨s, j⟩)}

/-- One operation for each original generator and authored source assembly. -/
abbrev AssembleIndex :=
  Σ g : Fin V.generatorCount, {s : V.RetainedChart (V.source g) // C.declared.authored (.inr s)}

/-- A scalar row for every readout and for every output coordinate of assembly. -/
abbrev RowIndex :=
  C.ReadIndex ⊕ (Σ a : C.AssembleIndex, Fin (V.rank (V.onSort a.1 a.2.val.val).val))

end AuthoredCharts

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
