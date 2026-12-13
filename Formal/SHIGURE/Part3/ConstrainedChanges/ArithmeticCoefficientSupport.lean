import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticRetainedResidual
import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticCoordinateSupport

/-! # Deriving support of the compiled equations from supported Laws -/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open PolynomialRealizations SemanticChanges SemanticChanges.CompletionCandidates
  PolynomialSupportedTerminals MvPolynomial DeclarationContext

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} (L : DiagramLaws P)
  (U : (v : P.shape.Vertex) → DeclarationContext (diagramPresentation P v))

/-- Every coefficient of a retained Law only uses coordinates of its
retained primitives. The coefficient may vanish after specialization. -/
theorem retained_coefficient (v : P.shape.Vertex) (i : L.Name v)
    (hi : ArithmeticSupport.names (P := diagramPresentation P v) (L.law v i) ⊆
      (U v).declarations)
    (j : Fin (P.rank v (L.law v i).2.1))
    (m : InputCoordinate (P.rank v) (L.law v i).1 →₀ ℕ) :
    (↑(coeff m ((P.universalRaw.vertex v).arithmeticResidual
      (algebraMap k P.Ambient) (L.law v i).2.2 j)).vars : Set P.Coordinate) ⊆
        retainedDiagramCoordinates P U := by
  apply vars_subset_of_endomorphism_congr
  intro f g h
  have read (b : P.Ambient →ₐ[k] P.Ambient) :=
    (P.universalRaw.vertex v).arithmeticResidual_coeff_baseChange
      (algebraMap k P.Ambient) b.toRingHom (L.law v i).2.2 j m
  have e (b : P.Ambient →ₐ[k] P.Ambient) :
      b.toRingHom.comp (algebraMap k P.Ambient) = algebraMap k P.Ambient :=
    RingHom.ext b.commutes
  exact (read f).symm.trans (Eq.trans (by rw [e, e, L.retained_residual U v i hi f g h j])
    (read g))

/-- All generators contributed by this vertex meet the original extra
polynomial support condition of Theorem 8.6. -/
theorem generator_support (v : P.shape.Vertex)
    (hi : ∀ i, ArithmeticSupport.names (P := diagramPresentation P v) (L.law v i) ⊆
      (U v).declarations) (p : P.Ambient) (hp : p ∈ L.generators v) :
    (↑p.vars : Set P.Coordinate) ⊆ retainedDiagramCoordinates P U := by
  unfold generators NaturalStructure.arithmeticGenerators at hp
  obtain ⟨⟨i,j⟩, h⟩ := (mem_finitePolynomialCoefficients _ p).mp hp
  obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.mp h
  exact L.retained_coefficient U v i (hi i) j m

end SHIGURE.ConstrainedChanges.DiagramLaws
