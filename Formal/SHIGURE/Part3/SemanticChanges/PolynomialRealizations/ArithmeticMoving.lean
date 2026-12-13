import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticIdeal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointNaturality

/-! # The closed locus of Chapter 6 Laws in the moving chart

The original change, its interpretation and all the fixed data remain unchanged.
The two independent families of Laws are tested on the original models. We
evaluate their residuals just once, at the universal change of Proposition 7.9.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData R i m n K ρ)
  {J₀ J₁ : Type u} (L₀ : J₀ → ArithmeticEquation R sig₀) (L₁ : J₁ → ArithmeticEquation R sig₁)

variable {S : Type u} [CommRing S] [Algebra R S]

/-- The condition on a semantic change is stated entirely on its two endpoint models. -/
def MovingTestSemanticPoint.SatisfiesLaws
    (p : MovingTestSemanticPoint (S := S) E₀ E₁ d₀ d₁ D) : Prop :=
  (∀ j, p.source.val.satisfiesLaw (algebraMap R S) (L₀ j).2.2) ∧
  (∀ j, p.target.val.satisfiesLaw (algebraMap R S) (L₁ j).2.2)

/-- Evaluate the given independent classifier at the identity algebra point. -/
def universalMovingChange :
    MovingTestSemanticPoint (S := MovingCoordinateRing E₀ E₁ d₀ d₁ D) E₀ E₁ d₀ d₁ D :=
  movingPointEquiv E₀ E₁ d₀ d₁ D (AlgHom.id R _)

/-- The entire original change, including all its state maps, specializes to the given point. -/
theorem universalMovingChange_map (φ : MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) :
    (universalMovingChange E₀ E₁ d₀ d₁ D).mapTestAlgebra E₀ E₁ d₀ d₁ D φ =
      movingPointEquiv E₀ E₁ d₀ d₁ D φ := by
  rw [universalMovingChange, ← movingPointEquiv_natural, AlgHom.comp_id]

variable [Finite J₀] [Finite J₁]

/-- The sum of the two finite residual ideals inside the original change ring. -/
def movingArithmeticIdeal : Ideal (MovingCoordinateRing E₀ E₁ d₀ d₁ D) :=
  (universalMovingChange E₀ E₁ d₀ d₁ D).source.val.arithmeticIdeal L₀ ⊔
    (universalMovingChange E₀ E₁ d₀ d₁ D).target.val.arithmeticIdeal L₁

/-- The chart equations cut out all the required independent semantic points. -/
theorem movingArithmeticIdeal_le_ker_iff (φ : MovingCoordinateRing E₀ E₁ d₀ d₁ D →ₐ[R] S) :
    movingArithmeticIdeal E₀ E₁ d₀ d₁ D L₀ L₁ ≤ RingHom.ker φ.toRingHom ↔
      (movingPointEquiv E₀ E₁ d₀ d₁ D φ).SatisfiesLaws E₀ E₁ d₀ d₁ D L₀ L₁ := by
  rw [movingArithmeticIdeal, sup_le_iff, NaturalStructure.arithmeticIdeal_le_ker_iff,
    NaturalStructure.arithmeticIdeal_le_ker_iff, ← universalMovingChange_map,
    MovingTestSemanticPoint.SatisfiesLaws, MovingTestSemanticPoint.mapTestAlgebra_source_val,
    MovingTestSemanticPoint.mapTestAlgebra_target_val]

end SHIGURE.PolynomialRealizations
