import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialBasisModelIsomorphisms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.TermNaturalMaps

/-! # Basis conjugation of the original total term evaluator

Proposition 7.9(2) uses the actual Part I structure isomorphism, so this
transformation retains every original term constructor, including strict binding.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R] {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {m : sig.SortType → ℕ}

/-- Proposition 7.9(2): arbitrary actual terms transform by input/output basis conjugation. -/
theorem NaturalStructure.term_totalValue_changeBasis
    (A : NaturalStructure R sig m) (G : PolynomialBasisFamily R m)
    {Γ : List sig.SortType} {s : sig.SortType} (t : Term sig Γ s)
    (S : Type u) [CommRing S] [Algebra R S]
    (xs : Assignment (fun s => Fin (m s) → S) Γ) :
    t.totalValue ((A.changeBasis G).toStructure S) xs =
      G⁻¹.natural.app S s
        (t.totalValue (A.toStructure S) (xs.map (G.natural.app S))) := by
  have h := (A.changeBasisInverse G S).totalValue_map t xs
  change G.natural.app S s (t.totalValue ((A.changeBasis G).toStructure S) xs) =
    t.totalValue (A.toStructure S) (xs.map (G.natural.app S)) at h
  rw [← h, PolynomialBasisFamily.inverse_apply]

end SHIGURE.PolynomialRealizations
