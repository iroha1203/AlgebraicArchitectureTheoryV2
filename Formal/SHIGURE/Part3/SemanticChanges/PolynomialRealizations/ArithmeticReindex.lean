import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingBasisComparisonTransport
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.MovingPointNaturality

/-! # Reindexing comparison arrows with the actual prescribed-data equality -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

variable {R : Type u} [CommRing R]
variable {sig₀ sig₁ K : Signature.{u}}
  [IsEmpty sig₀.Rel] [IsEmpty sig₀.Partial] [IsEmpty sig₁.Rel] [IsEmpty sig₁.Partial]
  {I₀ I₁ : Type u} {E₀ : I₀ → ActualPolynomialEquation sig₀}
  {E₁ : I₁ → ActualPolynomialEquation sig₁}
  {i : Interpretation (equationTheory E₀) (equationTheory E₁)}
  {a : sig₀.SortType → ℕ} {b : sig₁.SortType → ℕ} {ρ : K.SortType → ℕ}
  {d₀ : PrimitiveDegreeBounds sig₀} {d₁ : PrimitiveDegreeBounds sig₁}
  {D : MovingFixedData R i a b K ρ}

namespace NaturalLinearComparison

variable {D' : MovingFixedData R i a b K ρ}
  {p q r : MovingSemanticPoint E₀ E₁ d₀ d₁ D}

/-- The same comparison on reindexed models, including its fixed parts and square. -/
def reindex (h : D = D') (c : NaturalLinearComparison p q) :
    NaturalLinearComparison (p.transport h) (q.transport h) := by
  cases h
  exact c

/-- The four actual forward and inverse maps are independent of the reindexing proof. -/
theorem reindex_components (h : D = D') (c : NaturalLinearComparison p q) :
    (c.reindex h).sourceIso.hom = c.sourceIso.hom ∧
    (c.reindex h).sourceIso.inv = c.sourceIso.inv ∧
    (c.reindex h).targetIso.hom = c.targetIso.hom ∧
    (c.reindex h).targetIso.inv = c.targetIso.inv := by
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Proposition 7.9 comparison rule. Eliminate equality of prescribed data to compute the identity
comparison in the transported fiber. -/
theorem reindex_refl (h : D = D') :
    (refl p).reindex h = refl (p.transport h) := by
  cases h
  rfl

/-- Reindexing preserves the actual composite of two comparisons. -/
theorem reindex_trans (h : D = D') (c : NaturalLinearComparison p q) (e : NaturalLinearComparison q r) :
    (c.trans e).reindex h = (c.reindex h).trans (e.reindex h) := by
  cases h
  rfl

/-- The transported bases use the very same equality of fixed data. -/
def reindexAction (h : D = D') (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    {g : MovingBasisGroup D' // (p.transport h).changeBasis g = q.transport h} := by
  cases h
  exact w

/-- The actual action arrow commutes with the independent comparison readout. -/
theorem ofActionWitness_reindex (h : D = D') (w : {g : MovingBasisGroup D // p.changeBasis g = q}) :
    ofActionWitness (reindexAction h w) = (ofActionWitness w).reindex h := by
  cases h
  rfl

end NaturalLinearComparison
end SHIGURE.PolynomialRealizations
