import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateVertexIncidence
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies

/-! # Parameters of the fixed reference vertices -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open PolynomialDiagramSchema

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- Every parameter declaration at a fixed vertex contributes a reference
value, including at a vertex with no incident edges. -/
abbrev ReferenceParameterIndex (V : VertexSignatures) :=
  Σ v : V.FixedVertex, {i : Fin V.parameterCount // V.parameterAt v.val i}

/-- The written values of the declared parameters in the reference models. -/
abbrev ReferenceParameters (V : VertexSignatures) (k : Type u) :=
  V.ReferenceParameterIndex → k

variable (values : V.ReferenceParameters k)

/-- The coefficient sort is unchanged by a reference frame. The nullary
operation must therefore take the specified reference value. -/
def referenceParametersHold (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  ∀ i, A.parameter i.2.val = c (values i)

/-- The nullary preservation row for one original declaration. -/
def referenceParameterRow (i : V.ReferenceParameterIndex) : ScalarEquation V.signature k :=
  ⟨0, .parameter i.2.val, .scalar (values i)⟩

/-- The generated rows test exactly the declared reference values. -/
theorem referenceParameterRows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ i, (referenceParameterRow values i).Holds c A) ↔ referenceParametersHold values c A := by
  constructor
  · intro h i
    have e := h i R Fin.elim0
    simpa only [referenceParameterRow, SemanticData.eval, Algebra.algebraMap_self_apply] using e
  · intro h i T _ _ _
    exact congrArg (algebraMap R T) (h i)

/-- The constant preservation squares transport along the same candidate comparison. -/
theorem referenceParametersHold_of_comparison (c : k →+* R) {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (h : referenceParametersHold values c A) :
    referenceParametersHold values c B :=
  fun i => (congrFun g.parameter i.2.val).symm.trans (h i)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
