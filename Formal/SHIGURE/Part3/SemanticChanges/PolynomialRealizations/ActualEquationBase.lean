import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermNaturalMaps

/-! # Unconditional equations in the original typed term syntax

Only unconditional polynomial equalities are represented here. A positive
Horn antecedent is not silently discarded. The residual uses the polynomials
extracted from the original Part I evaluator on all coefficient algebras.
-/

universe u

namespace SHIGURE.PolynomialRealizations

/-- A literal Part I equation, with its ordered context and result sort. -/
structure ActualPolynomialEquation (sig : Signature.{u}) where
  context : List sig.SortType
  result : sig.SortType
  left : Term sig context result
  right : Term sig context result

/-- The written equation is an actual unconditional Part I Law. -/
def ActualPolynomialEquation.toLaw {sig : Signature.{u}} (E : ActualPolynomialEquation sig) :
    Law sig := Law.equality E.left E.right

/-- Any small family of literal equations supplies the required Laws of a real theory. -/
abbrev equationTheory {sig : Signature.{u}} {I : Type u}
    (E : I → ActualPolynomialEquation sig) : Theory.{u} :=
  ⟨sig, I, fun i => (E i).toLaw⟩

noncomputable section

open MvPolynomial

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}

/-- The actual equation's residual, retaining every output coordinate. -/
def ActualPolynomialEquation.residual (E : ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) (j : Fin (rank E.result)) :
    MvPolynomial (InputCoordinate rank E.context) R :=
  A.termPolynomial E.left j - A.termPolynomial E.right j

/-- Residual evaluation is the difference of the original two term values. -/
theorem ActualPolynomialEquation.residual_aeval (E : ActualPolynomialEquation sig)
    (A : NaturalStructure R sig rank) (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (rank s) → S) E.context) (j : Fin (rank E.result)) :
    aeval (assignmentCoordinatesEquiv rank S _ xs) (E.residual A j) =
      E.left.totalValue (A.toStructure S) xs j - E.right.totalValue (A.toStructure S) xs j := by
  rw [residual, map_sub, NaturalStructure.termPolynomial_aeval,
    NaturalStructure.termPolynomial_aeval]

end

end SHIGURE.PolynomialRealizations
