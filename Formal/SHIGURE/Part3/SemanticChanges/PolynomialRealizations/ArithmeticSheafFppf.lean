import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTest
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialFppfReflection

/-! # The arithmetic Law condition is local for every fppf cover -/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {k : Type u} [CommRing k] {X T T' : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

namespace SheafPolynomialStructure

variable (A : SheafPolynomialStructure X sig) (c : k →+* Γ(X, ⊤))
  {Δ : List sig.SortType} {s : sig.SortType}

/-- In Proposition 7.9(3) equality on the actual restrictions reflects equality of values.
Only the output module needs to be quasi-coherent. -/
theorem satisfiesLaw_iff_fppf (cover : FppfCover.{u,v} X)
    (L : PolynomialLaw k sig Δ s) (qc : IsQuasiCoherentModule (A.carrier s)) :
    A.SatisfiesLaw c L ↔ ∀ i (T : Scheme.{u}) (g : T ⟶ cover.X i),
      (A.arithmetic c (g ≫ cover.f i)).Satisfies L := by
  constructor
  · exact fun h i T g => h T (g ≫ cover.f i)
  · intro localLaw T g x
    apply modulePoint_eq_of_fppfTestPullbacks cover qc g
    intro i
    rw [A.arithmetic_test_over c (fppfPolynomialTestMap cover g i) L.left x,
      A.arithmetic_test_over c (fppfPolynomialTestMap cover g i) L.right x]
    exact localLaw i _ (cover.pullbackHom g i) _

end SheafPolynomialStructure
end SHIGURE.PolynomialRealizations
