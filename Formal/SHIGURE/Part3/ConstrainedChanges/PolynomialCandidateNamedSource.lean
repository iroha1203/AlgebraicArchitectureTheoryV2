import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedEquations
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLiteralGeneratorTerms
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateLiteralAuthoredCharts
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCompleteChartPresentation
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedReferences
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePrescribedCoefficients

/-! # Original named declarations and independent coordinate conditions -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open MvPolynomial PolynomialDiagramSchema CategoryTheory

variable {V : VertexSignatures} {k : Type u} [CommRing k]

/-- Original geometry and native declarations. Ordinary required Laws
and conditions of a chosen coordinate realization are written separately. -/
structure NamedGeometry (V : VertexSignatures) (k : Type u) [CommRing k] where
  strict : FixedValues V.signature k
  /-- Coefficient prescriptions on original primitives, without choosing fixed carrier coordinates. -/
  prescribedCoefficients : PrescribedCoefficients V.signature k := PrescribedCoefficients.empty _ _
  referenceValue : V.ReferenceValues k
  /-- Actual parameter values in the fixed reference vertices. -/
  referenceParameters : V.ReferenceParameters k
  referenceArrow : V.ReferenceArrows k
  native : V.NativeSource k
  nativeLawSupported : ∀ i, ScalarLawCompiler.NativeOccursAt (V := V) native.profile.original
    (native.lawVertex i) (native.law i)
  relationCount : ℕ
  relation : Fin relationCount → Relation V
  additionalCount : ℕ
  additional : Fin additionalCount → MvPolynomial V.signature.Slot k
  unitCount : ℕ
  units : Fin unitCount → MvPolynomial V.signature.Slot k
  fixedPaths : V.FixedPaths k

/-- Required polynomial conditions of the written coordinate realization.
These families retain the original typed expressions and declaration occurrence
indices. The input's actual named theory supplies its own Law declarations. -/
structure CoordinateConditions (V : VertexSignatures) (k : Type u) where
  vectorCount : ℕ
  vector : Fin vectorCount → VectorLaw V k
  scalarCount : ℕ
  scalarVertex : Fin scalarCount → Fin V.vertexCount
  scalar : Fin scalarCount → ScalarLaw V.signature k
  scalarSupported : ∀ i, ScalarLawCompiler.OccursAt (V := V) (fun f : Fin V.primitiveCount => f)
    (scalarVertex i) (scalar i)
  localVectorCount : ℕ
  localVector : Fin localVectorCount → LocalVectorLaw V k
  localScalarCount : ℕ
  localScalar : Fin localScalarCount → LocalScalarLaw V k

namespace CoordinateConditions

/-- The empty coordinate family adds no realization conditions. -/
def empty (V : VertexSignatures) (k : Type u) : CoordinateConditions V k where
  vectorCount := 0
  vector := Fin.elim0
  scalarCount := 0
  scalarVertex := Fin.elim0
  scalar := Fin.elim0
  scalarSupported i := i.elim0
  localVectorCount := 0
  localVector := Fin.elim0
  localScalarCount := 0
  localScalar := Fin.elim0

end CoordinateConditions

namespace NamedGeometry

/-- Assemble the existing coefficient-display data from the original
geometry and the separately supplied typed coordinate conditions.
No named theory is inferred from this coefficient interface. -/
def coefficientDeclarations (G : NamedGeometry V k) (C : CoordinateConditions V k)
    (translation : V.PolynomialTranslation k) (parameterTranslation : V.ParameterTranslation k) :
    Declarations V k where
  translation := translation
  parameterTranslation := parameterTranslation
  strict := G.strict
  referenceValue := G.referenceValue
  referenceArrow := G.referenceArrow
  vectorLawCount := C.vectorCount
  vectorLaw := C.vector
  scalarLawCount := C.scalarCount
  scalarLawVertex := C.scalarVertex
  scalarLaw := C.scalar
  scalarLawSupported := C.scalarSupported
  native := G.native
  nativeLawSupported := G.nativeLawSupported
  relationCount := G.relationCount
  relation := G.relation
  additionalCount := G.additionalCount
  additional := G.additional
  unitCount := G.unitCount
  units := G.units
  fixedPaths := G.fixedPaths
  localVectorLawCount := C.localVectorCount
  localVectorLaw := C.localVector
  localScalarLawCount := C.localScalarCount
  localScalarLaw := C.localScalar

end NamedGeometry

/-- The original source carries each literal named Law before generating
any coefficient rows. Coordinate conditions form an independent field. -/
structure NamedSource (V : VertexSignatures) (k : Type u) [CommRing k] where
  geometry : NamedGeometry V k
  charts : LiteralAuthoredCharts geometry.native
  replacements : LiteralGeneratorTerms charts.declared geometry.native
  coordinates : CoordinateConditions V k
  namedLawCount : ℕ
  namedLawVertex : Fin namedLawCount → Fin V.vertexCount
  namedLaw (i : Fin namedLawCount) :
    NamedEquation charts.declared geometry.native (namedLawVertex i)

namespace NamedSource

variable (S : NamedSource V k)

/-- The existing display compiles the very same written coordinate
conditions, geometry and native declarations of the source. -/
def coordinateDisplay : Declarations.WithAuthoredCharts V k where
  base := S.geometry.coefficientDeclarations S.coordinates
    S.replacements.polynomialTranslation S.replacements.parameterTranslation
  charts := S.charts.coefficientWriting

/-- A literal original Law retains its declaration index at its vertex. -/
abbrev NamedLawAt (v : Fin V.vertexCount) :=
  {i : Fin S.namedLawCount // S.namedLawVertex i = v}

/-- Read the literal Law at the original occurrence, independently of its
coordinate expansion and even if there are no output coordinates. -/
def namedLawAt (v : Fin V.vertexCount) (i : S.NamedLawAt v) :
    SHIGURE.Law (namedSignature S.charts.declared S.geometry.native v) :=
  i.property ▸ (S.namedLaw i.val).law

/-- Each literal original named Law contributes one coefficient row at
each of its original output coordinates. -/
abbrev NamedRowIndex := Σ i : Fin S.namedLawCount, (S.namedLaw i).OutputCoordinate

/-- Compile precisely the named AST kept at the original occurrence. -/
def namedRow (i : S.NamedRowIndex) : PolynomialDiagramSchema.ScalarEquation V.signature k :=
  (S.namedLaw i.1).row i.2

/-- The existing coordinate display supplies the reference vector rows.
Append the exact reference parameters and the squares for the named chart
and native scalar operations. -/
def referencePresentation : Presentation V.signature k :=
  ((S.coordinateDisplay.presentation.appendEquations
    (referenceParameterRow S.geometry.referenceParameters)).appendEquations
    (referenceChartRow S.charts.declared)).appendEquations
    (referenceNativeComponentRow S.geometry.native S.geometry.referenceValue)

/-- The original coefficient prescriptions contribute actual primitive
residuals, with their own domain in the ambient comparison groupoid. -/
def realizationPresentation : Presentation V.signature k :=
  S.referencePresentation.appendIntrinsicEquations S.geometry.prescribedCoefficients.row

/-- The fixed presentation retains all original geometric, native, named
Law and independent coordinate conditions. -/
def presentation : Presentation V.signature k :=
  S.realizationPresentation.appendEquations S.namedRow

variable {R : Type u} [CommRing R]

/-- The same assembled realization recognizes the full named reference
conditions along with the original coordinate display. -/
theorem realization_semantic_iff (c : k →+* R) (A : SemanticData V.signature R) :
    SemanticAdmissible S.realizationPresentation c A ↔
      SemanticAdmissible S.coordinateDisplay.presentation c A ∧
      NamedReferencesHold S.charts.declared S.geometry.native S.geometry.referenceValue
        S.geometry.referenceParameters c A ∧ S.geometry.prescribedCoefficients.Holds c A := by
  rw [realizationPresentation, Presentation.semanticAdmissible_appendIntrinsic_iff,
    referencePresentation, Presentation.semanticAdmissible_append_iff,
    Presentation.semanticAdmissible_append_iff, Presentation.semanticAdmissible_append_iff,
    referenceParameterRows_iff, referenceChartRows_iff, referenceNativeComponentRows_iff,
    S.geometry.prescribedCoefficients.rows_iff]
  constructor
  · rintro ⟨⟨⟨⟨coord, parameter⟩, chart⟩, native⟩, prescribed⟩
    exact ⟨coord, ⟨((S.coordinateDisplay.semantic_iff c A).mp coord).1.1.referenceAndShared.1,
      parameter, chart, native⟩, prescribed⟩
  · rintro ⟨coord, ref, prescribed⟩
    exact ⟨⟨⟨⟨coord, ref.parameter⟩, ref.chart⟩, ref.nativeComponent⟩, prescribed⟩

/-- The actual ambient endpoint already satisfies the coefficient specification
from the source. Ordinary named Law rows impose no ambient restriction. -/
theorem prescribed_of_ambient (c : k →+* R)
    (A : SemanticObject S.presentation.comparisonAmbient c) :
    S.geometry.prescribedCoefficients.Holds c A.val := by
  have ambient := (S.realizationPresentation.comparisonAmbient_append_iff S.namedRow c A.val).mp A.property
  exact (S.geometry.prescribedCoefficients.rows_iff c A.val).mp
    (S.referencePresentation.intrinsicRows_hold S.geometry.prescribedCoefficients.row c ambient)

/-- The original realization carried by the identical complete candidate. -/
def realizationCandidate (c : k →+* R) (A : SemanticObject S.presentation c) :
    SemanticObject S.realizationPresentation c :=
  ⟨A.val, ((S.realizationPresentation.semanticAdmissible_append_iff S.namedRow c A.val).mp A.property).1⟩

/-- Read the existing coordinate display from the same realization. -/
def coordinateDisplay_candidate (c : k →+* R) (A : SemanticObject S.realizationPresentation c) :
    SemanticObject S.coordinateDisplay.presentation c :=
  ⟨A.val, ((S.realization_semantic_iff c A.val).mp A.property).1⟩

/-- All reference conditions are recovered from the very candidate whose
literal named Laws and original diagram are evaluated. -/
theorem namedReferences_of_candidate (c : k →+* R) (A : SemanticObject S.presentation c) :
    NamedReferencesHold S.charts.declared S.geometry.native S.geometry.referenceValue
      S.geometry.referenceParameters c A.val :=
  ((S.realization_semantic_iff c A.val).mp (S.realizationCandidate c A).property).2.1

variable {T : Type u} [CommRing T] [Algebra R T]

/-- The exact original fixed signature is identified by the frames of this
candidate, on the current test algebra. -/
def referenceIso (c : k →+* R) (A : SemanticObject S.presentation c) (v : V.FixedVertex) :
    namedStructure (T := T) (v := v.val) S.charts.declared S.geometry.native c A.val ≅
      namedReferenceStructure (T := T) S.charts.declared S.geometry.native
        S.geometry.referenceValue S.geometry.referenceParameters c v :=
  namedReferenceIso _ _ _ _ c A.raw (S.namedReferences_of_candidate c A) v

/-- Every comparison of the original candidates commutes with their full
named reference identifications, using its actual frame comparison. -/
theorem referenceIso_comparison (c : k →+* R) {A B : SemanticObject S.presentation c}
    (g : SemanticComparison A.val B.val) (v : V.FixedVertex) :
    (namedComparisonMap (T := T) (v := v.val) S.charts.declared S.geometry.native c g) ≫
        (S.referenceIso (T := T) c B v).hom = (S.referenceIso (T := T) c A v).hom :=
  namedReferenceIso_comparison _ _ _ _ c A.raw B.raw
    (S.namedReferences_of_candidate c A) (S.namedReferences_of_candidate c B) g v

end NamedSource

namespace Declarations

/-- Read only the non-Law geometry and genuine native source from a legacy
coefficient display. -/
def namedGeometry (L : Declarations V k) (referenceParameters : V.ReferenceParameters k) :
    NamedGeometry V k where
  strict := L.strict
  referenceValue := L.referenceValue
  referenceParameters := referenceParameters
  referenceArrow := L.referenceArrow
  native := L.native
  nativeLawSupported := L.nativeLawSupported
  relationCount := L.relationCount
  relation := L.relation
  additionalCount := L.additionalCount
  additional := L.additional
  unitCount := L.unitCount
  units := L.units
  fixedPaths := L.fixedPaths

/-- Retain all legacy written Law conditions for coefficient-display
compatibility. This does not classify their original named-theory roles. -/
def legacyConditions (L : Declarations V k) : CoordinateConditions V k where
  vectorCount := L.vectorLawCount
  vector := L.vectorLaw
  scalarCount := L.scalarLawCount
  scalarVertex := L.scalarLawVertex
  scalar := L.scalarLaw
  scalarSupported := L.scalarLawSupported
  localVectorCount := L.localVectorLawCount
  localVector := L.localVectorLaw
  localScalarCount := L.localScalarLawCount
  localScalar := L.localScalarLaw

/-- The legacy adapter preserves exactly the entire coefficient display,
including the original order, occupied slots and typed row families. -/
theorem coefficientDeclarations_legacy (L : Declarations V k)
    (referenceParameters : V.ReferenceParameters k) :
    (L.namedGeometry referenceParameters).coefficientDeclarations L.legacyConditions
      L.translation L.parameterTranslation = L := by
  cases L
  rfl

/-- The independent semantic candidate domains agree for the entire legacy
display. No original interpretation is recovered from the coefficient data. -/
theorem legacyConditions_admissible_iff {R : Type u} [CommRing R] (L : Declarations V k)
    (referenceParameters : V.ReferenceParameters k) (c : k →+* R) (A : SemanticData V.signature R) :
    SemanticAdmissible ((L.namedGeometry referenceParameters).coefficientDeclarations L.legacyConditions
      L.translation L.parameterTranslation).presentation c A ↔
      SemanticAdmissible L.presentation c A := by
  rw [L.coefficientDeclarations_legacy]

end Declarations

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
