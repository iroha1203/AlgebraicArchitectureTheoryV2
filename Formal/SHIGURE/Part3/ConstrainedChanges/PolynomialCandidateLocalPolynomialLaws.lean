import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateTargetTerms
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateEquationFamilies

/-! # Vertex-local vector and scalar polynomial Laws

Implementation notes. Definition 8.5 presents the original Laws in their
vertex signatures. The terms are shared with translations so that a scalar
expression in any fixed chart can be used inside an original primitive application.
For the residual presentation, a typed tuple is numbered by the disjoint
union of the coordinates of its sorts. The independent interpretation
remains an equality of vector or scalar values at the unnumbered tuple.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures

open PolynomialDiagramSchema

variable {V : VertexSignatures} {k R : Type u} [CommRing k] [CommRing R]

/-- An original Law with vector output in the local polynomial language of Definition 8.5. -/
structure LocalVectorLaw (V : VertexSignatures) (k : Type u) where
  vertex : Fin V.vertexCount
  inputCount : ℕ
  input : Fin inputCount → V.SortAt vertex
  output : V.SortAt vertex
  lhs : V.TargetTerm vertex k input output
  rhs : V.TargetTerm vertex k input output

/-- An original Law with fixed scalar output in the local polynomial language of Definition 8.5. -/
structure LocalScalarLaw (V : VertexSignatures) (k : Type u) where
  vertex : Fin V.vertexCount
  inputCount : ℕ
  input : Fin inputCount → V.SortAt vertex
  lhs : V.TargetScalar vertex k input
  rhs : V.TargetScalar vertex k input

private abbrev LocalInput {v : Fin V.vertexCount} {q : ℕ} (Γ : Fin q → V.SortAt v) :=
  Σ i : Fin q, Fin (V.rank (Γ i).val)

private def localVariable {v : Fin V.vertexCount} {q : ℕ} (Γ : Fin q → V.SortAt v)
    (i : Fin q) (j : Fin (V.rank (Γ i).val)) :
    V.signature.CoordinateTerm k (Fintype.card (LocalInput Γ)) :=
  .variable (Fintype.equivFin (LocalInput Γ) ⟨i, j⟩)

private theorem localInput_surjective {v : Fin V.vertexCount} {q : ℕ}
    (Γ : Fin q → V.SortAt v) (T : Type u) :
    Function.Surjective (fun y : Fin (Fintype.card (LocalInput Γ)) → T =>
      fun i j => y (Fintype.equivFin (LocalInput Γ) ⟨i, j⟩)) := by
  intro x
  let η := Fintype.equivFin (LocalInput Γ)
  refine ⟨fun z => x (η.symm z).1 (η.symm z).2, ?_⟩
  funext i j
  change x (η.symm (η ⟨i, j⟩)).1 (η.symm (η ⟨i, j⟩)).2 = x i j
  rw [η.symm_apply_apply]

namespace LocalVectorLaw

variable (e : LocalVectorLaw V k)

/-- Interpret the original vector equality on every test algebra at every typed input. -/
def Holds (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : ∀ i, Fin (V.rank (e.input i).val) → T),
    e.lhs.value c A x = e.rhs.value c A x

/-- Compile one equation for each output coordinate, with all original input coordinates. -/
def row (j : Fin (V.rank e.output.val)) : ScalarEquation V.signature k :=
  ⟨_, e.lhs.build (localVariable e.input) j, e.rhs.build (localVariable e.input) j⟩

/-- The generated rows characterize independent vector Law satisfaction in Definition 8.5. -/
theorem rows_iff (c : k →+* R) (A : SemanticData V.signature R) :
    (∀ j, (e.row j).Holds c A) ↔ e.Holds c A := by
  constructor
  · intro h T _ _ x
    obtain ⟨y, rfl⟩ := localInput_surjective e.input T x
    funext j
    simpa only [ScalarEquation.Holds, row, localVariable, TargetTerm.build_value, SemanticData.eval]
      using h j T y
  · intro h j T _ _ y
    have atInput := congrFun (h T (fun i z => y (Fintype.equivFin (LocalInput e.input) ⟨i, z⟩))) j
    simpa only [row, localVariable, TargetTerm.build_value, SemanticData.eval] using atInput

/-- Every natural linear comparison in Definition 8.5 preserves the original vector Law. -/
theorem holds_of_comparison (c : k →+* R) {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (h : e.Holds c A) : e.Holds c B := by
  intro T _ _ x
  apply (g.symm.onCarrier e.output.val (S := T)).injective
  rw [e.lhs.value_comm c g.symm x, e.rhs.value_comm c g.symm x]
  exact h T _

end LocalVectorLaw

namespace LocalScalarLaw

variable (e : LocalScalarLaw V k)

/-- Interpret the original scalar equality on every test algebra at every typed input. -/
def Holds (c : k →+* R) (A : SemanticData V.signature R) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (x : ∀ i, Fin (V.rank (e.input i).val) → T),
    e.lhs.value c A x = e.rhs.value c A x

/-- Compile the single scalar row with exactly the original input coordinates. -/
def row : ScalarEquation V.signature k :=
  ⟨_, e.lhs.build (localVariable e.input), e.rhs.build (localVariable e.input)⟩

/-- The generated row characterizes independent scalar Law satisfaction in Definition 8.5. -/
theorem row_iff (c : k →+* R) (A : SemanticData V.signature R) :
    e.row.Holds c A ↔ e.Holds c A := by
  constructor
  · intro h T _ _ x
    obtain ⟨y, rfl⟩ := localInput_surjective e.input T x
    simpa only [ScalarEquation.Holds, row, localVariable, TargetScalar.build_value, SemanticData.eval]
      using h T y
  · intro h T _ _ y
    simpa only [row, localVariable, TargetScalar.build_value, SemanticData.eval]
      using h T (fun i z => y (Fintype.equivFin (LocalInput e.input) ⟨i, z⟩))

/-- Every comparison in Definition 8.5 agrees on the transported fixed scalar values. -/
theorem holds_of_comparison (c : k →+* R) {A B : SemanticData V.signature R}
    (g : SemanticComparison A B) (h : e.Holds c A) : e.Holds c B := by
  intro T _ _ x
  exact (e.lhs.value_comm c g.symm x).trans ((h T _).trans (e.rhs.value_comm c g.symm x).symm)

end LocalScalarLaw
end SHIGURE.ConstrainedChanges.PolynomialCandidates.WrittenDiagram.VertexSignatures
