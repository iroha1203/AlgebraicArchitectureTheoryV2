import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSupport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticBinding

/-! # Declaration support of residual polynomials on a free chart

Both structures use the same ranks and scalar map. We keep all ambient input
positions, so comparing the retained primitive maps requires no change of
variables, even when a sort occurs more than once.
-/

universe u
namespace SHIGURE.PolynomialRealizations.ArithmeticSupport

open RealizationFamilies DeclarationContext ConstrainedChanges.PolynomialNaturalMaps

variable {k R : Type u} [CommRing k] [CommRing R]
  {P : PrimitivePresentation.{u}} [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {U : DeclarationContext P} {rank : P.signature.SortType → ℕ}
  (A B : NaturalStructure R P.signature rank) (c : k →+* R)
  (ht : ∀ f, Declaration.total f ∈ U.declarations → A.total f = B.total f)
  (hq : ∀ q, Declaration.quantity q ∈ U.declarations → A.quantity q = B.quantity q)

include ht hq

/-- Evaluation API for Definition 6.1. Only the primitive symbols occurring in the
term are needed because the common free chart fixes zero, addition and scaling. -/
private theorem value_eq_of_symbols_subset {Γ : List P.signature.SortType}
    {s : P.signature.SortType} (p : PolynomialTerm k P.signature Γ s)
    (hp : symbols p ⊆ U.declarations) (S : Type u) [CommRing S] [Algebra R S]
    (x : Assignment (fun t => Fin (rank t) → S) Γ) :
    (A.arithmetic c S).value x p = (B.arithmetic c S).value x p := by
  induction p with
  | var i => rfl
  | zero t => rfl
  | @add t a b ia ib =>
    exact congrArg₂ ((A.arithmetic c S).add t) (ia (fun _ ha => hp (.inl ha)))
      (ib (fun _ hb => hp (.inr hb)))
  | @smul t r a ia =>
    exact congrArg ((A.arithmetic c S).scale t r) (ia hp)
  | total f a ih =>
    simp only [CarrierArithmetic.value]
    refine congr ?_ ?_
    · funext y
      simp only [NaturalStructure.toStructure_total, ht f (hp (Set.mem_insert _ _))]
    · apply Assignment.ext
      intro t i
      exact ih ⟨t, i⟩ (fun _ ha =>
        hp (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨t, i⟩, ha⟩)))
  | quantity q a ih =>
    simp only [CarrierArithmetic.value]
    refine congr ?_ ?_
    · funext y
      simp only [NaturalStructure.toStructure_quantity, hq q (hp (Set.mem_insert _ _))]
    · apply Assignment.ext
      intro t i
      exact ih ⟨t, i⟩ (fun _ ha =>
        hp (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨t, i⟩, ha⟩)))

/-- On every coefficient algebra, the retained symbols determine the entire
natural map used to extract the coordinates of a Definition 6.1 term. -/
theorem arithmeticTermMap_eq_of_symbols_subset {Γ : List P.signature.SortType}
    {s : P.signature.SortType} (p : PolynomialTerm k P.signature Γ s)
    (hp : symbols p ⊆ U.declarations) :
    A.arithmeticTermMap c p = B.arithmeticTermMap c p := by
  apply NaturalMap.ext
  intro S inst alg
  funext x j
  exact congrFun (value_eq_of_symbols_subset A B c ht hq p hp S
    ((assignmentCoordinatesEquiv rank S Γ).symm x)) j.down

/-- Residual API for Proposition 7.9. Retaining the declarations of both sides
of the Law suffices to preserve its generic polynomial at each output coordinate. -/
theorem arithmeticResidual_eq_of_names_subset (l : ArithmeticEquation k P.signature)
    (hl : names l ⊆ U.declarations) (j : Fin (rank l.2.1)) :
    A.arithmeticResidual c l.2.2 j = B.arithmeticResidual c l.2.2 j := by
  rw [A.arithmeticResidual_eq_sub, B.arithmeticResidual_eq_sub,
    arithmeticTermMap_eq_of_symbols_subset A B c ht hq l.2.2.left
      (fun _ h => hl (.inr (Set.mem_insert_of_mem _ (.inl h)))),
    arithmeticTermMap_eq_of_symbols_subset A B c ht hq l.2.2.right
      (fun _ h => hl (.inr (Set.mem_insert_of_mem _ (.inr h))))]

end SHIGURE.PolynomialRealizations.ArithmeticSupport
