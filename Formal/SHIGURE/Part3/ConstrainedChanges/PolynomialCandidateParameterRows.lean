import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateMixedTermRows
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidatePartIComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies

/-! # Preservation of vertex-local parameter declarations -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open SHIGURE PolynomialDiagramSchema
variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- A declared source parameter with its original generating edge. -/
abbrev ParameterIndex (V : VertexSignatures) :=
  Σ g : Fin V.generatorCount, {i : Fin V.parameterCount // V.parameterAt (V.source g) i}

/-- A generator replaces a declared source constant by a closed target
scalar term. Only target-local parameters occur in the target signature. -/
abbrev ParameterTranslation (V : VertexSignatures) (k : Type u) :=
  (i : V.ParameterIndex) → SHIGURE.Term (V.partISignature (V.target i.1) k) [] none

variable (p : V.ParameterTranslation k)

/-- The original source parameter value agrees with its translated value on
each test algebra. The state function on the coefficient sort is the identity. -/
def parameterSquare (c : k →+* R) (A : SemanticData V.signature R) (i : V.ParameterIndex) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T],
    algebraMap R T (A.parameter i.2.val) =
      (p i).totalValue (partIStructure c A) Assignment.empty

/-- Compile a parameter preservation equation using the same actual closed
target term that supplies the generator interpretation. -/
def parameterRow (i : V.ParameterIndex) : ScalarEquation V.signature k :=
  ⟨0, .parameter i.2.val, buildPartITerm (p i) Assignment.empty⟩

/-- The residual tests preservation on every coefficient algebra. -/
theorem parameterRows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ i, (parameterRow p i).Holds c A) ↔ ∀ i, parameterSquare p c A i := by
  have value (i : V.ParameterIndex) (T : Type u) [CommRing T] [Algebra R T] (x : Fin 0 → T) :
      A.eval c x (parameterRow p i).rhs =
        (p i).totalValue (partIStructure c A) Assignment.empty := by
    simpa only [parameterRow, evalPartICoordinateInput, Assignment.map_empty] using
      eval_buildPartITerm c A x (p i) Assignment.empty
  constructor
  · intro h i T _ _
    exact (h i T Fin.elim0).trans (value i T Fin.elim0)
  · intro h i T _ _ x
    exact (h i T).trans (value i T x).symm

/-- Parameter preservation transports along the original comparison, which
fixes coefficient carriers and retains the parameter values. -/
theorem parameterSquare_of_comparison (c : k →+* R) {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (i : V.ParameterIndex) (h : parameterSquare p c A i) :
    parameterSquare p c B i := by
  intro T _ _
  have retained := congrArg (algebraMap R T) (congrFun g.parameter i.2.val)
  have comm := partIComparison_value_comm (T := T) c g (p i) Assignment.empty
  rw [Assignment.map_empty] at comm
  exact retained.symm.trans ((h T).trans comm)

end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
