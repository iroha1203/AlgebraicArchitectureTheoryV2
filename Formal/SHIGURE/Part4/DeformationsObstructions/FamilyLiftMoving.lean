import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointNaturality
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftNatural
import Formal.SHIGURE.Part4.DeformationsObstructions.FamilyLiftObstruction

/-!
# Theorem 12.2 for the chart of all changes in Proposition 7.9

Implementation notes. Both models and the linear change vary over the
test algebra. We reduce them together by `mapTestAlgebra` because reducing
only the state matrices would omit the two endpoint equations. The fixed
reducts are prescribed by the same data over the base ring throughout.
-/

noncomputable section
namespace SHIGURE.FamilyLift
open PolynomialRealizations

universe u
variable {k R B C : Type u} [CommRing k] [CommRing R] [CommRing B] [CommRing C]
  [Algebra k R] [Algebra k B] [Algebra k C]
  {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} (E₀ : I₀ → ActualPolynomialEquation sig₀)
  (E₁ : I₁ → ActualPolynomialEquation sig₁)
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {m : sig₀.SortType → ℕ} {n : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  (d₀ : PrimitiveDegreeBounds sig₀) (d₁ : PrimitiveDegreeBounds sig₁)
  (D : MovingFixedData k i m n K ρ)
  (π : B →ₐ[k] R) (y : MovingTestSemanticPoint (S := R) E₀ E₁ d₀ d₁ D)

/-- Theorem 12.2 identifies the point fiber of the full residual quotient
with changes reducing to the prescribed models and arrow of Setting 12.1. -/
def movingLifts :
    Points π (movingPointEquiv E₀ E₁ d₀ d₁ D) y ≃
      Solutions (fun x => MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D x π) y :=
  FamilyLift.compare π (movingPointEquiv E₀ E₁ d₀ d₁ D)
    (movingPointEquiv E₀ E₁ d₀ d₁ D)
    (fun x => MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D x π)
    (fun q => movingPointEquiv_natural E₀ E₁ d₀ d₁ D q π) y

/-- Restriction to the fiber uses the composition law of Proposition 7.9
for coefficient maps over the same reduced algebra. -/
def movingMap (π' : C →ₐ[k] R) (g : B →ₐ[k] C) (hg : π'.comp g = π)
    (x : Solutions (fun z => MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D z π) y) :
    Solutions (fun z => MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D z π') y :=
  ⟨MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D x.val g,
    (MovingTestSemanticPoint.mapTestAlgebra_comp E₀ E₁ d₀ d₁ D x.val g π').trans
      ((congrArg (MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D x.val) hg).trans
        x.property)⟩

/-- The comparison in Theorem 12.2 commutes with coefficient change
on both fibers, even before imposing the square-zero condition. -/
theorem movingNatural (π' : C →ₐ[k] R) (g : B →ₐ[k] C) (hg : π'.comp g = π)
    (f : Points π (movingPointEquiv E₀ E₁ d₀ d₁ D) y) :
    movingLifts E₀ E₁ d₀ d₁ D π' y
        (mapPoint π π' g hg (movingPointEquiv E₀ E₁ d₀ d₁ D) y f) =
      movingMap E₀ E₁ d₀ d₁ D π y π' g hg (movingLifts E₀ E₁ d₀ d₁ D π y f) :=
  Subtype.ext (movingPointEquiv_natural E₀ E₁ d₀ d₁ D f.val g)

/-- The matrix component of the comparison recovers every state map
of the reduced change in the specified bases of Setting 12.1. -/
theorem movingMatrix (f : Points π (movingPointEquiv E₀ E₁ d₀ d₁ D) y) :
    (movingLifts E₀ E₁ d₀ d₁ D π y f).val.change.val.val.matrices.map π.toRingHom =
      y.change.val.val.matrices := by
  let x := movingLifts E₀ E₁ d₀ d₁ D π y f
  exact (MovingTestSemanticPoint.mapTestAlgebra_change_matrices
    E₀ E₁ d₀ d₁ D x.val π).symm.trans (congrArg
      (fun p : MovingTestSemanticPoint (S := R) E₀ E₁ d₀ d₁ D => p.change.val.val.matrices)
      x.property)

/-- For the square-zero extension of Setting 12.1, the specified class
of (12.1) detects simultaneous liftability of both endpoints and the change. -/
theorem movingZero (hp : Function.Surjective π) (h : RingHom.ker π ^ 2 = ⊥) :
    obstruction π (movingPointEquiv E₀ E₁ d₀ d₁ D) y hp = 0 ↔
      Nonempty (Solutions
        (fun x => MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D x π) y) :=
  zero_iff π (movingPointEquiv E₀ E₁ d₀ d₁ D) (movingPointEquiv E₀ E₁ d₀ d₁ D)
    (fun x => MovingTestSemanticPoint.mapTestAlgebra E₀ E₁ d₀ d₁ D x π)
    (fun q => movingPointEquiv_natural E₀ E₁ d₀ d₁ D q π) y hp h

end SHIGURE.FamilyLift
