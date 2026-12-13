import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialTestNaturality
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialCoordinates

/-! # Chapter 6 arithmetic on actual sheaf-valued inputs

All operations are transported along the equivalence between a module
point and its top section on the test. In particular the scalar is pulled
back along the test morphism before acting on that section.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent RealizationFamilies

variable {k : Type u} [CommRing k] {X T T' : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial]

namespace SheafPolynomialStructure

variable (A : SheafPolynomialStructure X sig) (c : k →+* Γ(X, ⊤))

/-- The canonical module operations of Definition 6.1 on each test scheme. -/
def arithmetic (g : T ⟶ X) : CarrierArithmetic k (A.toStructure T g) where
  zero s := (modulePointTopEquiv (A.carrier s) g).symm 0
  add s a b := (modulePointTopEquiv (A.carrier s) g).symm
    (modulePointTopEquiv (A.carrier s) g a + modulePointTopEquiv (A.carrier s) g b)
  scale s r a := (modulePointTopEquiv (A.carrier s) g).symm
    (g.appTop.hom (c r) • modulePointTopEquiv (A.carrier s) g a)

/-- Equality of the original polynomial expressions on every test scheme. -/
def SatisfiesLaw {Δ : List sig.SortType} {s : sig.SortType} (L : PolynomialLaw k sig Δ s) : Prop :=
  ∀ (T : Scheme.{u}) (g : T ⟶ X), (A.arithmetic c g).Satisfies L

variable (g : T ⟶ X) (s : sig.SortType)

/-- Definition 6.1 evaluation rule. Transporting arithmetic through the point to section equivalence
reduces the zero constructor to module zero. -/
theorem arithmetic_zero :
    modulePointTopEquiv (A.carrier s) g ((A.arithmetic c g).zero s) = 0 :=
  Equiv.apply_symm_apply _ _

/-- Addition of two point values is addition of their sections. -/
theorem arithmetic_add (a b : ModulePoint (A.carrier s) g) :
    modulePointTopEquiv (A.carrier s) g ((A.arithmetic c g).add s a b) =
      modulePointTopEquiv (A.carrier s) g a + modulePointTopEquiv (A.carrier s) g b :=
  Equiv.apply_symm_apply _ _

/-- Scalar action on a point uses the composite coefficient map. -/
theorem arithmetic_scale (r : k) (a : ModulePoint (A.carrier s) g) :
    modulePointTopEquiv (A.carrier s) g ((A.arithmetic c g).scale s r a) =
      g.appTop.hom (c r) • modulePointTopEquiv (A.carrier s) g a :=
  Equiv.apply_symm_apply _ _

end SheafPolynomialStructure
end SHIGURE.PolynomialRealizations
