import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateNamedSignature
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedComponents

/-! # All original native scalar components at fixed reference vertices -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open PolynomialDiagramSchema

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]
variable (N : V.NativeSource k)

/-- Each name is an actual scalar quantity component of the fixed vertex's
named signature, even when that vertex has no incident arrows. -/
abbrev ReferenceNativeComponentIndex :=
  Σ v : V.FixedVertex, V.NativeComponentAt N v.val

variable (values : V.ReferenceValues k)

/-- The scalar reference square uses the corresponding component of the
same original reference primitive polynomial. -/
def referenceNativeComponentRow (i : ReferenceNativeComponentIndex N) : ScalarEquation V.signature k :=
  (V.referencePrimitive values ⟨i.1, i.2.primitive⟩).componentEquation i.2.index

/-- The scalar squares are independent conditions on the actual natural
operations, with identity on the coefficient sort. -/
def referenceNativeComponentsHold (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  ∀ i : ReferenceNativeComponentIndex N,
    (V.referencePrimitive values ⟨i.1, i.2.primitive⟩).ComponentHolds c A i.2.index

/-- The generated family tests exactly the scalar quantity squares of the fixed vertices. -/
theorem referenceNativeComponentRows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ i, (referenceNativeComponentRow N values i).Holds c A) ↔
      referenceNativeComponentsHold N values c A :=
  ⟨fun h i => ((V.referencePrimitive values ⟨i.1, i.2.primitive⟩).componentEquation_iff c A i.2.index).mp (h i),
    fun h i => ((V.referencePrimitive values ⟨i.1, i.2.primitive⟩).componentEquation_iff c A i.2.index).mpr (h i)⟩

/-- Every original scalar component square transports under the candidate comparison. -/
theorem referenceNativeComponentsHold_of_comparison (c : k →+* R) {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (h : referenceNativeComponentsHold N values c A) :
    referenceNativeComponentsHold N values c B :=
  fun i => (V.referencePrimitive values ⟨i.1, i.2.primitive⟩).componentReflect c g.symm
    i.2.fixed i.2.index (h i)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
