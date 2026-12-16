import Formal.SHIGURE.Part4.DoubleDescent.PolyDeclField
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialQuadraticExamples

/-! # Distinguishing two actual operations on the integral structure line -/

noncomputable section
namespace SHIGURE.PolyDecl.Example
open AlgebraicGeometry CategoryTheory PolynomialRealizations
  SheafPolynomialQuadraticExamples SymmetricSheafDegreeExamples

/-- The quadratic operation on every scheme over the integral spectrum. -/
def quadratic : Bounded line line 2 := ⟨square, square_hasDegreeLE_two⟩

/-- The same zero operation passes the degree bound one. -/
theorem zero_linear : HasSheafDegreeLE line line 1 (zeroNaturalMap line line) := by
  intro h k U ι κ _ _ b c j
  exact (zero_hasDegreeLE_zero _ _ h k U ι κ b c j).trans (Nat.zero_le _)

/-- The zero operation with the same declared bound as squaring. -/
def vanish : Bounded line line 2 :=
  ⟨zeroNaturalMap line line, by
    intro h k U ι κ _ _ b c j
    exact (zero_linear h k U ι κ b c j).trans (by decide)⟩

/-- The generic affine test rules out the smaller bound for exactly one of the two. -/
theorem degree_contrast : HasSheafDegreeLE line line 1 vanish.val ∧
    ¬ HasSheafDegreeLE line line 1 quadratic.val :=
  ⟨zero_linear, square_not_hasDegreeLE_one⟩

/-- Even at the same rank and bound, identity maps need not preserve operations. -/
theorem contrast : Square quadratic quadratic (𝟙 line) (𝟙 line) ∧
    ¬ Square quadratic vanish (𝟙 line) (𝟙 line) := by
  refine ⟨Square.identity _, fun h => degree_contrast.2 ?_⟩
  rw [(square_id_iff _ _).mp h]
  exact degree_contrast.1

end SHIGURE.PolyDecl.Example
