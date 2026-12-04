import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.StructureLinearResiduals

/-! # Original primitive equations before imposing endpoint Laws

The raw semantic condition is the actual Part I translated value graph at
every coefficient algebra. It does not mention coefficients or residuals.
Once endpoint Laws hold, it is equivalent to the original primitive-preserving
natural linear family, with no extra condition and no choice of a model arrow.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open SemanticChanges

variable {R : Type u} [CommRing R] {T₀ T₁ : Theory.{u}}
  [IsEmpty T₀.signature.Rel] [IsEmpty T₀.signature.Partial]
  [IsEmpty T₁.signature.Rel] [IsEmpty T₁.signature.Partial]
  {m : T₀.signature.SortType → ℕ} {n : T₁.signature.SortType → ℕ}
  (i : Interpretation T₀ T₁)

/-- All actual translated total and quantity graphs, independently of endpoint Laws. -/
def StructureLinearPreservesAll (A : NaturalStructure R T₀.signature m)
    (B : NaturalStructure R T₁.signature n) (H : NaturalLinearStateFamily R i.onSort m n) : Prop :=
  ∀ (S : Type u) [CommRing S] [Algebra R S],
    (∀ (f : T₀.signature.Total)
      (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.totalArity f).inputs),
      (i.translation.operation (.total f)).Evaluates (B.toStructure S)
        ((xs.map (H.app S)).mapSorts i.onSort)
        (H.app S _ ((A.toStructure S).total f xs))) ∧
    (∀ (q : T₀.signature.Quantity)
      (xs : Assignment (fun s => Fin (m s) → S) (T₀.signature.quantityArity q).inputs),
      (i.translation.operation (.quantity q)).Evaluates (B.toStructure S)
        ((xs.map (H.app S)).mapSorts i.onSort)
        (H.app S _ ((A.toStructure S).quantity q xs)))

/-- Once Laws are satisfied, these are exactly the original primitive equations. -/
theorem structureLinearPreservesAll_models_iff (A : NaturalModel R T₀ m)
    (B : NaturalModel R T₁ n) (H : NaturalLinearStateFamily R i.onSort m n) :
    StructureLinearPreservesAll i A.val B.val H ↔ LinearPreservesAll i A B H := by
  constructor
  · intro h S inst alg
    exact { total := (h S).1
            relation := fun r => isEmptyElim r
            partialDomain := fun p => isEmptyElim p
            partialValue := fun p => isEmptyElim p
            quantity := (h S).2 }
  · intro h S inst alg
    exact ⟨(h S).total, (h S).quantity⟩

end SHIGURE.PolynomialRealizations
