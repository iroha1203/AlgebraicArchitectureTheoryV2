import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedTermBridge

/-! # Literal authored chart replacements -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {k : Type u} [CommRing k]

/-- Original nonshared readout and assembly replacements, in their genuine
named target language and finite translated contexts. -/
structure LiteralAuthoredCharts (N : V.NativeSource k) where
  declared : V.ChartDeclarations
  read (g : Fin V.generatorCount) (s : V.RetainedChart (V.source g)) (j : Fin (V.rank s.val.val))
      (a : declared.authored (.inl ⟨s, j⟩)) :
    SHIGURE.Term (namedSignature declared N (V.target g))
      [V.vectorSort (V.target g) (V.onSort g s.val)] none
  assemble (g : Fin V.generatorCount) (s : V.RetainedChart (V.source g))
      (a : declared.authored (.inr s)) :
    SHIGURE.Term (namedSignature declared N (V.target g))
      (finContext (fun _ : Fin (V.rank s.val.val) => none))
      (V.vectorSort (V.target g) (V.onSort g s.val))

namespace LiteralAuthoredCharts

variable {N : V.NativeSource k}

/-- Write the literal chart replacements for the coefficient compiler,
which can introduce auxiliary coordinate expressions when lowering genuine
native components. -/
def coefficientWriting (C : LiteralAuthoredCharts N) : V.AuthoredCharts k where
  declared := C.declared
  read g s j a := liftNamedTerm (C.read g s j a)
  assemble g s a := liftNamedTerm (C.assemble g s a)

/-- Migrate a legacy chart replacement whose written term has the actual
declared chart support. -/
def ofSupported (C : V.AuthoredCharts k) (h : C.Support) : LiteralAuthoredCharts N where
  declared := C.declared
  read g s j a := selectNamedTerm (C.read g s j a) (h.read g s j a)
  assemble g s a := selectNamedTerm (C.assemble g s a) (h.assemble g s a)

/-- Legacy migration and coefficient writing recover each old typed term
and the same chart declarations. -/
theorem ofSupported_coefficientWriting (C : V.AuthoredCharts k) (h : C.Support) :
    (ofSupported (N := N) C h).coefficientWriting = C := by
  cases C with
  | mk declared read assemble =>
    change AuthoredCharts.mk declared _ _ = AuthoredCharts.mk declared read assemble
    congr 1
    · funext g s j a
      exact liftNamedTerm_selectNamedTerm _ (h.read g s j a)
    · funext g s a
      exact liftNamedTerm_selectNamedTerm _ (h.assemble g s a)

end LiteralAuthoredCharts

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
