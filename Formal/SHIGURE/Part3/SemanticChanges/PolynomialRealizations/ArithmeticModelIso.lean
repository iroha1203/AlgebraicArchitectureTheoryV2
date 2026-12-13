import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFree
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisonGroupoid

/-! # Chapter 6 Laws under the endpoint comparisons of Proposition 7.9(2)

Each natural linear isomorphism acts on term values over every test algebra.
The inverse family lifts any target assignment to a source assignment.
-/

universe u
namespace SHIGURE.PolynomialRealizations.NaturalLinearModelIso

open RealizationFamilies

variable {R k : Type u} [CommRing R] [CommRing k] {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {m : T.signature.SortType → ℕ} {A B : NaturalModel R T m}
  {Γ : List T.signature.SortType} {s : T.signature.SortType}
  (e : NaturalLinearModelIso A B) (c : k →+* R)

/-- For Proposition 7.9(2), the primitive equations and linearity of an endpoint
comparison transport the value of every Definition 6.1 term. -/
theorem arithmetic_map (S : Type u) [CommRing S] [Algebra R S]
    (x : Assignment (fun t => Fin (m t) → S) Γ) (p : PolynomialTerm k T.signature Γ s) :
    e.hom.app S s ((A.val.arithmetic c S).value x p) =
      (B.val.arithmetic c S).value (x.map (e.hom.app S)) p := by
  refine CarrierArithmetic.value_map (A.val.arithmetic c S) (B.val.arithmetic c S)
    (e.structureMap S) ?_ ?_ ?_ x p
  · intro t
    exact map_zero (e.toNaturalLinearStateIso.carrierEquiv S t)
  · intro t a b
    exact e.hom.app_add S t a b
  · intro t r a
    exact e.hom.app_smul S t (algebraMap R S (c r)) a

include e

/-- The inverse family in Proposition 7.9(2) supplies preimages for all inputs
to a Law, including repeated sorts and the empty context. -/
private theorem map_satisfiesLaw (L : PolynomialLaw k T.signature Γ s)
    (h : A.val.satisfiesLaw c L) : B.val.satisfiesLaw c L := by
  intro S inst alg x
  have hx : (x.map (e.inv.app S)).map (e.hom.app S) = x := by
    apply Assignment.ext
    intro t i
    exact e.toNaturalLinearStateIso.hom_inv_apply S t (x i)
  have he := congrArg (e.hom.app S s) (h S (x.map (e.inv.app S)))
  rw [e.arithmetic_map c S, e.arithmetic_map c S, hx] at he
  exact he

/-- Proposition 7.9(2) on each endpoint. A natural linear model isomorphism
preserves and reflects every Chapter 6 Law with its given coefficient map. -/
theorem satisfiesLaw_iff (L : PolynomialLaw k T.signature Γ s) :
    A.val.satisfiesLaw c L ↔ B.val.satisfiesLaw c L :=
  ⟨e.map_satisfiesLaw c L, e.symm.map_satisfiesLaw c L⟩

end SHIGURE.PolynomialRealizations.NaturalLinearModelIso
