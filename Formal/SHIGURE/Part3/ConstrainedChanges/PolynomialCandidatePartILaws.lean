import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIVectorCompatibility

/-! # From the generated local Law rows to actual Part I models

A local vector or scalar equation is lowered to the positive equality Law
of Part I. The candidate structure realizes these Laws on every coefficient
algebra exactly when the original polynomial equations hold there.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- The Part I Law presents the same two original vector expressions. -/
def LocalVectorLaw.partILaw (e : LocalVectorLaw V k) :
    SHIGURE.Law (V.partISignature e.vertex k) :=
  SHIGURE.Law.equality e.lhs.toPartI e.rhs.toPartI

/-- The Part I Law presents the same two original scalar expressions. -/
def LocalScalarLaw.partILaw (e : LocalScalarLaw V k) :
    SHIGURE.Law (V.partISignature e.vertex k) :=
  SHIGURE.Law.equality e.lhs.toPartI e.rhs.toPartI

/-- Every independently satisfied local vector Law holds on the Part I structure
over the chosen test algebra of the same candidate. -/
theorem LocalVectorLaw.partILaw_holds (e : LocalVectorLaw V k) (c : k →+* R)
    (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T]
    (h : e.Holds c A) :
    e.partILaw.Holds (partIStructure (v := e.vertex) (T := T) c A) := by
  rw [LocalVectorLaw.partILaw, SHIGURE.Law.holds_equality_totalValue_iff]
  intro x
  rw [e.lhs.toPartI_value c A x, e.rhs.toPartI_value c A x]
  exact h T (partIInputs x)

/-- Every independently satisfied local scalar Law holds on the Part I structure
over the chosen test algebra of the same candidate. -/
theorem LocalScalarLaw.partILaw_holds (e : LocalScalarLaw V k) (c : k →+* R)
    (A : SemanticData V.signature R) {T : Type u} [CommRing T] [Algebra R T]
    (h : e.Holds c A) :
    e.partILaw.Holds (partIStructure (v := e.vertex) (T := T) c A) := by
  rw [LocalScalarLaw.partILaw, SHIGURE.Law.holds_equality_totalValue_iff]
  intro x
  rw [e.lhs.toPartI_value c A x, e.rhs.toPartI_value c A x]
  exact h T (partIInputs x)

namespace Declarations

variable (L : Declarations V k)

/-- The original ordinary scalar Laws declared at this vertex. -/
abbrev ScalarLawAt (v : Fin V.vertexCount) :=
  {i : Fin L.scalarLawCount // L.scalarLawVertex i = v}

/-- The original raw native Laws declared at this vertex. -/
abbrev NativeLawAt (v : Fin V.vertexCount) :=
  {i : Fin L.native.lawCount // L.native.lawVertex i = v}

/-- An original scalar Law is supported at the vertex where it is declared. -/
theorem scalarLawAt_support (v : Fin V.vertexCount) (i : L.ScalarLawAt v) :
    ScalarLawCompiler.OccursAt (V := V) (fun f : Fin V.primitiveCount => f) v (L.scalarLaw i.val) :=
  Eq.mp (congrArg (fun w =>
    ScalarLawCompiler.OccursAt (V := V) (fun f : Fin V.primitiveCount => f) w (L.scalarLaw i.val))
    i.property) (L.scalarLawSupported i.val)

/-- Support of the original native Law at its declaring vertex supplies
support of the normal form consumed by the Part I compiler. -/
theorem nativeLawAt_support (v : Fin V.vertexCount) (i : L.NativeLawAt v) :
    ScalarLawCompiler.OccursAt (V := V) L.native.profile.original v (L.native.law i.val).declared.compile :=
  Eq.mp (congrArg (fun w =>
    ScalarLawCompiler.OccursAt (V := V) L.native.profile.original w (L.native.law i.val).declared.compile)
    i.property) (ScalarLawCompiler.NativeOccursAt.compile L.native.profile.original
      (L.native.lawVertex i.val) (L.nativeLawSupported i.val))

/-- Retype the original scalar Law in the local polynomial language. -/
def scalarLocalLaw (v : Fin V.vertexCount) (i : L.ScalarLawAt v) : LocalScalarLaw V k :=
  ScalarLawCompiler.localLaw (V := V) (fun f : Fin V.primitiveCount => f) v (L.scalarLaw i.val)
    (L.scalarLawAt_support v i)

/-- Retype the same declared normal form used by the original native assembly equation. -/
def nativeLocalLaw (v : Fin V.vertexCount) (i : L.NativeLawAt v) : LocalScalarLaw V k :=
  ScalarLawCompiler.localLaw (V := V) L.native.profile.original v
    (L.native.law i.val).declared.compile (L.nativeLawAt_support v i)

/-- The Part I theory of the original vertex-local polynomial Laws. Its
names remember the supplied declaration indexes. -/
def partILocalTheory (v : Fin V.vertexCount) : SHIGURE.Theory.{u} where
  signature := V.partISignature v k
  LawName := ULift.{u}
    ({i : Fin L.vectorLawCount // (L.vectorLaw i).vertex = v} ⊕
      ({i : Fin L.localVectorLawCount // (L.localVectorLaw i).vertex = v} ⊕
        ({i : Fin L.localScalarLawCount // (L.localScalarLaw i).vertex = v} ⊕
          (L.ScalarLawAt v ⊕ L.NativeLawAt v))))
  law n := match n.down with
    | .inl ⟨i, same⟩ => same ▸ (L.vectorLaw i).toLocal.partILaw
    | .inr (.inl ⟨i, same⟩) => same ▸ (L.localVectorLaw i).partILaw
    | .inr (.inr (.inl ⟨i, same⟩)) => same ▸ (L.localScalarLaw i).partILaw
    | .inr (.inr (.inr (.inl i))) => (L.scalarLocalLaw v i).partILaw
    | .inr (.inr (.inr (.inr i))) => (L.nativeLocalLaw v i).partILaw

/-- Find the actual Part I Law name of an original scalar occurrence. -/
def scalarPartILawName (v : Fin V.vertexCount) (i : L.ScalarLawAt v) : (L.partILocalTheory v).LawName :=
  ⟨.inr (.inr (.inr (.inl i)))⟩

/-- Find the actual Part I Law name of an original native occurrence. -/
def nativePartILawName (v : Fin V.vertexCount) (i : L.NativeLawAt v) : (L.partILocalTheory v).LawName :=
  ⟨.inr (.inr (.inr (.inr i)))⟩

/-- This Law name carries the exact local expression retyped from the original scalar input. -/
theorem law_scalarPartILawName (v : Fin V.vertexCount) (i : L.ScalarLawAt v) :
    (L.partILocalTheory v).law (L.scalarPartILawName v i) = (L.scalarLocalLaw v i).partILaw :=
  rfl

/-- This Law name uses the normal form of the same original native input. -/
theorem law_nativePartILawName (v : Fin V.vertexCount) (i : L.NativeLawAt v) :
    (L.partILocalTheory v).law (L.nativePartILawName v i) = (L.nativeLocalLaw v i).partILaw :=
  rfl

private theorem partILocalTheory_holds (c : k →+* R) (A : SemanticData V.signature R)
    {T : Type u} [CommRing T] [Algebra R T] (h : L.StructureHolds c A) (v : Fin V.vertexCount) :
    (L.partILocalTheory v).Holds (partIStructure (v := v) (T := T) c A) := by
  rintro ⟨n⟩
  rcases n with ⟨i, same⟩ | ⟨i, same⟩ | ⟨i, same⟩ | i | i
  · subst v
    exact (L.vectorLaw i).toLocal.partILaw_holds c A
      (((L.vectorLaw i).toLocal_holds_iff c A).mpr (h.equations.vectors i))
  · subst v
    exact (L.localVectorLaw i).partILaw_holds c A (h.localLaws.1 i)
  · subst v
    exact (L.localScalarLaw i).partILaw_holds c A (h.localLaws.2 i)
  · exact (L.scalarLocalLaw v i).partILaw_holds c A
      (ScalarLawCompiler.localLaw_holds (V := V) (fun f : Fin V.primitiveCount => f) v c A
        (L.scalarLaw i.val) (L.scalarLawAt_support v i) (h.scalar i.val))
  · letI := c.toAlgebra
    let S := L.native
    let e := S.law i.val
    have compiled := (NativeTyping.raw_iff (S.profile.restrict A) S.profile.quantity_fixed h.native.1 e).mpr
      (h.native.2 i.val)
    exact (L.nativeLocalLaw v i).partILaw_holds c A
      (ScalarLawCompiler.localLaw_holds (V := V) S.profile.original v c A
        e.declared.compile (L.nativeLawAt_support v i) compiled)

/-- The same generated candidate produces a genuine Part I model of its
vertex-local Laws. Modelhood comes from the already generated rows. -/
def partILocalModel (c : k →+* R) (A : SemanticObject L.presentation c) (v : Fin V.vertexCount)
    (T : Type u) [CommRing T] [Algebra R T] : SHIGURE.Model (L.partILocalTheory v) :=
  ⟨partIStructure (T := T) c A.val,
    L.partILocalTheory_holds c A.val (T := T) ((L.semantic_iff c A.val).mp A.property).1 v⟩

/-- A genuine Part I interpretation of the original local theories pulls back
the target model of the very same rule candidate to a source model. -/
def partILocalPullback (c : k →+* R) (A : SemanticObject L.presentation c)
    {s t : Fin V.vertexCount} (i : SHIGURE.Interpretation (L.partILocalTheory s) (L.partILocalTheory t))
    (T : Type u) [CommRing T] [Algebra R T] : SHIGURE.Model (L.partILocalTheory s) :=
  i.pullbackModel (L.partILocalModel c A t T)

end Declarations
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
