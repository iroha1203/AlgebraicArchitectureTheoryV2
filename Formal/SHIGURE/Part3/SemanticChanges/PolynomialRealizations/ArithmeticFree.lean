import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticEvaluation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermNaturalMaps

/-! # Chapter 6 Laws on every algebra of a free chart

The scalar map into the coefficient ring is explicit. Composing it with
the test algebra map avoids an extra choice of algebra structure on the test.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.NaturalStructure

open RealizationFamilies MvPolynomial ConstrainedChanges.PolynomialNaturalMaps

variable {k R : Type u} [CommRing k] [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {rank : sig.SortType → ℕ}
  {Γ : List sig.SortType} {s : sig.SortType}
  (A : NaturalStructure R sig rank) (c : k →+* R)

/-- The usual free module operations at the given test algebra. -/
def arithmetic (S : Type u) [CommRing S] [Algebra R S] :
    CarrierArithmetic k (A.toStructure S) where
  zero _ := fun _ => 0
  add _ a b := fun j => a j + b j
  scale _ r a := fun j => algebraMap R S (c r) * a j

/-- The original two sides agree on every input over every coefficient algebra. -/
def satisfiesLaw (L : PolynomialLaw k sig Γ s) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S], (A.arithmetic c S).Satisfies L

/-- Evaluation commutes with the actual structural map on coefficients. -/
theorem arithmetic_map {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (x : Assignment (fun t => Fin (rank t) → S) Γ)
    (p : PolynomialTerm k sig Γ s) :
    (A.structureMap f).onSort s ((A.arithmetic c S).value x p) =
      (A.arithmetic c T).value (x.map (A.structureMap f).onSort) p := by
  apply CarrierArithmetic.value_map
  · intro t
    funext j
    exact map_zero f
  · intro t a b
    funext j
    exact map_add f (a j) (b j)
  · intro t r a
    funext j
    exact (map_mul f (algebraMap R S (c r)) (a j)).trans
      (congrArg (· * f (a j)) (f.commutes (c r)))

/-- The natural operation supplied by an arbitrary Part II polynomial term. -/
def arithmeticTermMap (p : PolynomialTerm k sig Γ s) :
    NaturalMap R (InputCoordinate rank Γ) (ULift.{u} (Fin (rank s))) where
  app S _ _ x j :=
    (A.arithmetic c S).value ((assignmentCoordinatesEquiv rank S Γ).symm x) p j.down
  naturality {S _} _ _ _ _ f x j :=
    congrFun (A.arithmetic_map c f ((assignmentCoordinatesEquiv rank S Γ).symm x) p) j.down

/-- Residual of an original Law at a generic assignment, with all output coordinates. -/
def arithmeticResidual (L : PolynomialLaw k sig Γ s) (j : Fin (rank s)) :
    MvPolynomial (InputCoordinate rank Γ) R :=
  extract (A.arithmeticTermMap c L.left) ⟨j⟩ - extract (A.arithmeticTermMap c L.right) ⟨j⟩

end SHIGURE.PolynomialRealizations.NaturalStructure
