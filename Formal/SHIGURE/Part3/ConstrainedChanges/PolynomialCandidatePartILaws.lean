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

/-- The Part I theory of the original vertex-local polynomial Laws. Its
names remember the supplied declaration indexes. -/
def partILocalTheory (v : Fin V.vertexCount) : SHIGURE.Theory.{u} where
  signature := V.partISignature v k
  LawName := ULift.{u}
    ({i : Fin L.vectorLawCount // (L.vectorLaw i).vertex = v} ⊕
      ({i : Fin L.localVectorLawCount // (L.localVectorLaw i).vertex = v} ⊕
        {i : Fin L.localScalarLawCount // (L.localScalarLaw i).vertex = v}))
  law n := match n.down with
    | .inl ⟨i, same⟩ => same ▸ (L.vectorLaw i).toLocal.partILaw
    | .inr (.inl ⟨i, same⟩) => same ▸ (L.localVectorLaw i).partILaw
    | .inr (.inr ⟨i, same⟩) => same ▸ (L.localScalarLaw i).partILaw

private theorem partILocalTheory_holds (c : k →+* R) (A : SemanticData V.signature R)
    {T : Type u} [CommRing T] [Algebra R T] (h : L.StructureHolds c A) (v : Fin V.vertexCount) :
    (L.partILocalTheory v).Holds (partIStructure (v := v) (T := T) c A) := by
  rintro ⟨n⟩
  rcases n with ⟨i, same⟩ | ⟨i, same⟩ | ⟨i, same⟩
  · subst v
    exact (L.vectorLaw i).toLocal.partILaw_holds c A
      (((L.vectorLaw i).toLocal_holds_iff c A).mpr (h.equations.vectors i))
  · subst v
    exact (L.localVectorLaw i).partILaw_holds c A (h.localLaws.1 i)
  · subst v
    exact (L.localScalarLaw i).partILaw_holds c A (h.localLaws.2 i)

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
