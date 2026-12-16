import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverArithmetic
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafZariski

/-! # Keeping the original Zariski restrictions in Theorem 10.3 -/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent PolynomialRealizations RealizationFamilies
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}}
  {R : Type u} [CommRing R] {J : Type u} (c : R →+* Γ(X, ⊤))
  (L : J → ArithmeticEquation R sig) (opens : Scheme.OpenCover.{v} X)

/-- Arithmetic Laws on the original members of the Zariski cover. -/
theorem zariski_iff (D : CoeffPairs.Data (models E rank d) opens.f) :
    arithmeticModelProperty E rank d c L (global E rank d (arithmeticOpenFamily opens) D) ↔
      ∀ i, arithmeticModelProperty E rank d ((opens.f i).appTop.hom.comp c) L (D.obj i) :=
  global_iff E rank d (arithmeticOpenFamily opens) c L D

/-- Effective descent for the open cover, including every linear state map. -/
def zariskiEquivalence :
    (arithmeticModelProperty E rank d c L).FullSubcategory ≌
      (localLaws E rank d (arithmeticOpenFamily opens) c L).FullSubcategory :=
  (arithmetic E rank d (arithmeticOpenFamily opens) c L).asEquivalence

/-- The component of the new comparison is the same pulled arrow
as in the all-test formulation of Proposition 7.9. -/
theorem zariski_map {A B : (arithmeticModelProperty E rank d c L).FullSubcategory}
    (h : A ⟶ B) (i : opens.I₀) :
    (((zariskiEquivalence E rank d c L opens).functor.map h).hom.hom.hom i) =
      h.hom.pullback (opens.f i) :=
  arithmeticZariskiEquivalence_map E rank d c L opens h i

end SHIGURE.PolyCover
