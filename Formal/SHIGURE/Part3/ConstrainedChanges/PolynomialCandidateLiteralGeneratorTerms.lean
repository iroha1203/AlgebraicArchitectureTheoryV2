import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedTermBridge
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTargetSquares
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateParameterRows

/-! # Original primitive and parameter replacement terms -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE

variable {V : VertexSignatures} {k : Type u} [CommRing k]

/-- Original typed generator replacements, including terms using genuine
native scalar names. Coordinate syntax is produced from these terms by
the coefficient compiler. -/
structure LiteralGeneratorTerms (C : V.ChartDeclarations) (N : V.NativeSource k) where
  primitive (i : V.PreservationIndex) :
    SHIGURE.Term (namedSignature C N (V.target i.1))
      (finContext (V.translatedInput i)) (V.vectorSort (V.target i.1) (V.onSort i.1 (V.sourceOutput i)))
  parameter (i : V.ParameterIndex) :
    SHIGURE.Term (namedSignature C N (V.target i.1)) [] none

namespace LiteralGeneratorTerms

variable {C : V.ChartDeclarations} {N : V.NativeSource k}

/-- Compile each literal primitive replacement into the existing
coefficient row constructor. -/
def polynomialTranslation (G : LiteralGeneratorTerms C N) : V.PolynomialTranslation k :=
  fun i => .original (liftNamedTerm (G.primitive i))

/-- Compile each literal parameter replacement into the existing scalar
coefficient row constructor. -/
def parameterTranslation (G : LiteralGeneratorTerms C N) : V.ParameterTranslation k :=
  fun i => liftNamedTerm (G.parameter i)

/-- Embed an old replacement family whose terms themselves have the
original signature support. This is an adapter for legacy inputs. -/
def ofSupported (primitive : V.PolynomialTranslation k) (parameter : V.ParameterTranslation k)
    (ps : ∀ i, C.supports (primitive i).toPartI) (qs : ∀ i, C.supports (parameter i)) :
    LiteralGeneratorTerms C N where
  primitive i := selectNamedTerm (primitive i).toPartI (ps i)
  parameter i := selectNamedTerm (parameter i) (qs i)

/-- A migrated primitive replacement compiles to exactly the old typed term. -/
theorem ofSupported_primitive (primitive : V.PolynomialTranslation k) (parameter : V.ParameterTranslation k)
    (ps : ∀ i, C.supports (primitive i).toPartI) (qs : ∀ i, C.supports (parameter i))
    (i : V.PreservationIndex) :
    ((ofSupported (N := N) primitive parameter ps qs).polynomialTranslation i).toPartI =
      (primitive i).toPartI :=
  liftNamedTerm_selectNamedTerm _ (ps i)

/-- A migrated parameter replacement compiles to exactly the old typed term. -/
theorem ofSupported_parameter (primitive : V.PolynomialTranslation k) (parameter : V.ParameterTranslation k)
    (ps : ∀ i, C.supports (primitive i).toPartI) (qs : ∀ i, C.supports (parameter i)) :
    (ofSupported (N := N) primitive parameter ps qs).parameterTranslation = parameter := by
  funext i
  exact liftNamedTerm_selectNamedTerm _ (qs i)

/-- Migrating a supported legacy generator term preserves the entire
primitive preservation row, including its written right-hand side. -/
theorem ofSupported_preservationRow (primitive : V.PolynomialTranslation k)
    (parameter : V.ParameterTranslation k) (ps : ∀ i, C.supports (primitive i).toPartI)
    (qs : ∀ i, C.supports (parameter i)) :
    V.preservationRow (ofSupported (N := N) primitive parameter ps qs).polynomialTranslation =
      V.preservationRow primitive := by
  funext r
  simp only [preservationRow, ofSupported_primitive]

end LiteralGeneratorTerms

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
