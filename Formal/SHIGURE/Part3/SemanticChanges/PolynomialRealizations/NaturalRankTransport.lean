import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalSignatureRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.CoefficientTransport

/-! # Exact rank transport of natural polynomial structures

Shared fixed carriers have prescribed ranks. These APIs eliminate arbitrary
equalities of rank families, and retain the actual Part I structure, generic
coefficients and independent coefficient base change. They make no choice
of a carrier isomorphism.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

variable {R R' : Type u} [CommRing R] [CommRing R'] {sig : Signature.{u}}
  {rank rank' rank'' : sig.SortType → ℕ}

/-- Transport by equality of the specified rank family. -/
def NaturalStructure.changeRank (A : NaturalStructure R sig rank) (same : rank = rank') :
    NaturalStructure R sig rank' := same ▸ A

/-- Reflexive rank transport keeps the independent primitive families. -/
@[simp] theorem NaturalStructure.changeRank_rfl (A : NaturalStructure R sig rank) :
    A.changeRank rfl = A := rfl

/-- Successive exact rank transports agree with their composite equality. -/
theorem NaturalStructure.changeRank_trans (A : NaturalStructure R sig rank)
    (h : rank = rank') (k : rank' = rank'') :
    (A.changeRank h).changeRank k = A.changeRank (h.trans k) := by
  cases h
  cases k
  rfl

/-- The inverse equality recovers the original rank-indexed primitive structure. -/
theorem NaturalStructure.changeRank_symm (A : NaturalStructure R sig rank) (h : rank = rank') :
    (A.changeRank h).changeRank h.symm = A := by
  cases h
  rfl

/-- Generic coefficients undergo the same explicit rank-family transport. -/
theorem NaturalStructure.coefficients_changeRank (A : NaturalStructure R sig rank)
    (h : rank = rank') :
    (A.changeRank h).coefficients =
      cast (congrArg (CoefficientStructure R sig) h) A.coefficients := by
  cases h
  rfl

/-- Arbitrary coefficient maps commute with exact rank transport. -/
theorem NaturalStructure.changeRank_baseChange (A : NaturalStructure R sig rank)
    (h : rank = rank') (f : R →+* R') :
    (A.changeRank h).baseChange f = (A.baseChange f).changeRank h := by
  cases h
  rfl

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The actual Part I structure is unchanged by exact rank-family transport. -/
theorem NaturalStructure.toStructure_changeRank (A : NaturalStructure R sig rank)
    (h : rank = rank') (U : Type u) [CommRing U] [Algebra R U] :
    (A.changeRank h).toStructure U = A.toStructure U := by
  cases h
  rfl

/-- Restriction and rank transport induce the same pulled-back rank equality. -/
theorem NaturalStructure.changeRank_restrict {small : Signature.{u}}
    (A : NaturalStructure R sig rank) (h : rank = rank') (names : SignatureNames small sig) :
    (A.changeRank h).restrict names =
      (A.restrict names).changeRank (congrArg (fun r => r ∘ names.onSort) h) := by
  cases h
  rfl

end SHIGURE.PolynomialRealizations
