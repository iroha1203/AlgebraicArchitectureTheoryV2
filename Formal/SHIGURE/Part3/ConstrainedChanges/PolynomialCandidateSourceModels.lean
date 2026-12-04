import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSource
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartINativeRawTerms

/-! # The literal original theory and models of the same candidate -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource

open SHIGURE

variable {V : VertexSignatures} {k : Type u} [CommRing k]
variable (S : NamedSource V k)

/-- All original raw native Laws at their declaring vertex. -/
abbrev NativeLawAt (v : Fin V.vertexCount) :=
  {i : Fin S.geometry.native.lawCount // S.geometry.native.lawVertex i = v}

private theorem nativeOccursAt (v : Fin V.vertexCount) (i : S.NativeLawAt v) :
    ScalarLawCompiler.NativeOccursAt (V := V) S.geometry.native.profile.original v
      (S.geometry.native.law i.val) :=
  Eq.mp (congrArg (fun w => ScalarLawCompiler.NativeOccursAt (V := V)
    S.geometry.native.profile.original w (S.geometry.native.law i.val)) i.property)
    (S.geometry.nativeLawSupported i.val)

/-- The actual named theory retains literal named and raw native required
Law occurrences. Coordinate realization conditions have their separate rows. -/
def namedTheory (v : Fin V.vertexCount) : SHIGURE.Theory.{u} where
  signature := namedSignature S.charts.declared S.geometry.native v
  LawName := ULift.{u} (S.NamedLawAt v ⊕ S.NativeLawAt v)
  law n := match n.down with
    | .inl i => S.namedLawAt v i
    | .inr i => nativeWrittenPartILaw S.charts.declared S.geometry.native v
      (S.geometry.native.law i.val) (S.nativeOccursAt v i)

/-- The literal source index is an actual required Law name. -/
def originalLawName (v : Fin V.vertexCount) (i : S.NamedLawAt v) : (S.namedTheory v).LawName :=
  ⟨Sum.inl i⟩

/-- The original native source index is an actual required Law name. -/
def originalNativeLawName (v : Fin V.vertexCount) (i : S.NativeLawAt v) :
    (S.namedTheory v).LawName :=
  ⟨Sum.inr i⟩

/-- The literal source Law body is retained exactly, including when its
coefficient residual family is empty. -/
theorem originalLawName_body (v : Fin V.vertexCount) (i : S.NamedLawAt v) :
    (S.namedTheory v).law (S.originalLawName v i) = S.namedLawAt v i :=
  rfl

/-- The native source body is the typed elaboration of its original raw
syntax, with the original occurrence at its declaring vertex. -/
theorem originalNativeLawName_body (v : Fin V.vertexCount) (i : S.NativeLawAt v) :
    (S.namedTheory v).law (S.originalNativeLawName v i) =
      nativeWrittenPartILaw S.charts.declared S.geometry.native v (S.geometry.native.law i.val)
        (S.nativeOccursAt v i) :=
  rfl

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]

/-- The full domain checks all old coordinate/geometric conditions and
every original literal named Law at every test algebra. -/
theorem semantic_iff (c : k →+* R) (A : SemanticData V.signature R) :
    SemanticAdmissible S.presentation c A ↔
      SemanticAdmissible S.realizationPresentation c A ∧
        ∀ i (T : Type u) [CommRing T] [Algebra R T],
          (S.namedLaw i).law.Holds (namedStructure (T := T) S.charts.declared S.geometry.native c A) := by
  rw [presentation, Presentation.semanticAdmissible_append_iff]
  constructor
  · intro h
    exact ⟨h.1, fun i => ((S.namedLaw i).rows_iff c A).mp (fun j => h.2 ⟨i,j⟩)⟩
  · intro h
    exact ⟨h.1, fun i => ((S.namedLaw i.1).rows_iff c A).mpr (h.2 i.1) i.2⟩

/-- The same independent datum with all coordinate and native conditions. -/
def coordinateCandidate (c : k →+* R) (A : SemanticObject S.presentation c) :
    SemanticObject S.coordinateDisplay.presentation c :=
  S.coordinateDisplay_candidate c (S.realizationCandidate c A)

/-- Satisfaction of the full original named theory follows from the
generated literal rows and the same candidate's raw native Law data. -/
theorem namedStructure_holds (c : k →+* R) (A : SemanticObject S.presentation c) (v : Fin V.vertexCount) :
    (S.namedTheory v).Holds (namedStructure (v := v) (T := T) S.charts.declared S.geometry.native c A.val) := by
  rintro ⟨i | i⟩
  · obtain ⟨i, atV⟩ := i
    subst v
    exact ((S.semantic_iff c A.val).mp A.property).2 i T
  · have h := ((S.coordinateDisplay.semantic_iff c A.val).mp (S.coordinateCandidate c A).property).1.1.native
    exact nativeWrittenPartILaw_holds S.charts.declared S.geometry.native v c A.val
      (S.geometry.native.law i.val) (S.nativeOccursAt v i) h i.val rfl

/-- Each independently admissible candidate gives the actual named model at
every declared vertex and every coefficient test algebra. -/
def modelAt (c : k →+* R) (A : SemanticObject S.presentation c) (v : Fin V.vertexCount) :
    SHIGURE.Model (S.namedTheory v) :=
  ⟨namedStructure (T := T) S.charts.declared S.geometry.native c A.val,
    S.namedStructure_holds c A v⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures.NamedSource
