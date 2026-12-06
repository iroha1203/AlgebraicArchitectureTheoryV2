import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationCoefficients
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.BoundedRestriction
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalInterpretationTermDegree

/-! # Exact degree conditions for general polynomial term translations

Proposition 7.9(4) allows arbitrary typed replacement terms. A prescribed
bounded source family is obtained exactly when each original target term's
generic polynomial has the corresponding source degree bound. The condition
is checked before coordinate renaming and is equivalent to boundedness of the
actual Part I natural model pullback.

## Implementation notes

The exact criterion permits cancellation and degree drop. The separate
structural term weight gives a computable sufficient condition from target
primitive bounds. Arbitrary coefficient changes preserve boundedness even
when they lower degree; no injectivity or flatness premise is imposed.
-/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations

open MvPolynomial

variable {R : Type u} [CommRing R]

/-- Renaming by an equivalence preserves and reflects any upper total-degree bound. -/
theorem rename_equiv_mem_restrictTotalDegree_iff {I J : Type u} {n : ℕ}
    (e : I ≃ J) (p : MvPolynomial I R) :
    rename e p ∈ MvPolynomial.restrictTotalDegree J R n ↔
      p ∈ MvPolynomial.restrictTotalDegree I R n := by
  constructor
  · intro hp
    have h := rename_mem_restrictTotalDegree e.symm hp
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id_apply] using h
  · exact rename_mem_restrictTotalDegree e

variable {S T : Theory.{u}}
  [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {rank : T.signature.SortType → ℕ}

/-- The exact generic degree test on the original replacement terms, before the ordered input rename. -/
def TranslationDegreeAt (i : Interpretation S T) (A : NaturalModel R T rank)
    (d : PrimitiveDegreeBounds S.signature) : Prop :=
  (∀ f j, A.val.termPolynomial (i.translation.operation (.total f)) j ∈
    MvPolynomial.restrictTotalDegree _ R (d.total f)) ∧
  (∀ q j, A.val.termPolynomial (i.translation.operation (.quantity q)) j ∈
    MvPolynomial.restrictTotalDegree _ R (d.quantity q))

/-- Proposition 7.9(4)'s exact criterion is equivalent to bounds on the actual interpreted model. -/
theorem NaturalModel.interpretationPullback_hasDegreeBounds_iff (i : Interpretation S T)
    (A : NaturalModel R T rank) (d : PrimitiveDegreeBounds S.signature) :
    (A.interpretationPullback i).val.HasDegreeBounds d ↔ TranslationDegreeAt i A d := by
  constructor
  · intro hA
    constructor
    · intro f j
      have h := hA.1 f j
      rw [NaturalModel.interpretationPullback_coefficients_total] at h
      exact (rename_equiv_mem_restrictTotalDegree_iff _ _).1 h
    · intro q j
      have h := hA.2 q j
      rw [NaturalModel.interpretationPullback_coefficients_quantity] at h
      exact (rename_equiv_mem_restrictTotalDegree_iff _ _).1 h
  · intro hA
    constructor
    · intro f j
      rw [NaturalModel.interpretationPullback_coefficients_total]
      exact rename_mem_restrictTotalDegree _ (hA.1 f j)
    · intro q j
      rw [NaturalModel.interpretationPullback_coefficients_quantity]
      exact rename_mem_restrictTotalDegree _ (hA.2 q j)

/-- Identity translations impose exactly the original primitive degree condition. -/
theorem translationDegreeAt_identity_iff (A : NaturalModel R T rank)
    (d : PrimitiveDegreeBounds T.signature) :
    TranslationDegreeAt (Interpretation.identity T) A d ↔ A.val.HasDegreeBounds d := by
  rw [← NaturalModel.interpretationPullback_hasDegreeBounds_iff,
    NaturalModel.interpretationPullback_identity]

/-- Composite degree tests are exactly successive tests on the actual intermediate pullback. -/
theorem translationDegreeAt_comp_iff {V : Theory.{u}}
    [IsEmpty V.signature.Rel] [IsEmpty V.signature.Partial]
    {rankV : V.signature.SortType → ℕ}
    (v : Interpretation T V) (i : Interpretation S T) (A : NaturalModel R V rankV)
    (d : PrimitiveDegreeBounds S.signature) :
    TranslationDegreeAt (v.comp i) A d ↔
      TranslationDegreeAt i (A.interpretationPullback v) d := by
  rw [← NaturalModel.interpretationPullback_hasDegreeBounds_iff,
    ← NaturalModel.interpretationPullback_hasDegreeBounds_iff,
    NaturalModel.interpretationPullback_comp]

omit [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] in
/-- Every coefficient homomorphism preserves the exact generic replacement-term degree condition. -/
theorem TranslationDegreeAt.baseChange {i : Interpretation S T}
    {A : NaturalModel R T rank} {d : PrimitiveDegreeBounds S.signature}
    (hA : TranslationDegreeAt i A d) {R' : Type u} [CommRing R'] (f : R →+* R') :
    TranslationDegreeAt i (A.baseChange f) d := by
  constructor
  · intro op j
    change (A.val.baseChange f).termPolynomial (i.translation.operation (.total op)) j ∈
      MvPolynomial.restrictTotalDegree _ R' (d.total op)
    rw [NaturalStructure.termPolynomial_baseChange]
    exact map_mem_restrictTotalDegree f (hA.1 op j)
  · intro q j
    change (A.val.baseChange f).termPolynomial (i.translation.operation (.quantity q)) j ∈
      MvPolynomial.restrictTotalDegree _ R' (d.quantity q)
    rw [NaturalStructure.termPolynomial_baseChange]
    exact map_mem_restrictTotalDegree f (hA.2 q j)

omit [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial] in
/-- Structural weights of the actual replacement terms give a uniform sufficient degree test. -/
theorem TranslationDegreeAt.of_termWeight (i : Interpretation S T)
    (A : NaturalModel R T rank) (dS : PrimitiveDegreeBounds S.signature)
    (dT : PrimitiveDegreeBounds T.signature) (hA : A.val.HasDegreeBounds dT)
    (ht : ∀ f, dT.termWeight (i.translation.operation (.total f)) ≤ dS.total f)
    (hq : ∀ q, dT.termWeight (i.translation.operation (.quantity q)) ≤ dS.quantity q) :
    TranslationDegreeAt i A dS := by
  constructor
  · intro f j
    rw [mem_restrictTotalDegree]
    exact (A.val.termPolynomial_totalDegree_le dT hA _ j).trans (ht f)
  · intro q j
    rw [mem_restrictTotalDegree]
    exact (A.val.termPolynomial_totalDegree_le dT hA _ j).trans (hq q)

/-- The structural sufficient test produces actual bounded interpreted models with all original Laws. -/
theorem NaturalModel.interpretationPullback_hasDegreeBounds_of_termWeight
    (i : Interpretation S T) (A : NaturalModel R T rank)
    (dS : PrimitiveDegreeBounds S.signature) (dT : PrimitiveDegreeBounds T.signature)
    (hA : A.val.HasDegreeBounds dT)
    (ht : ∀ f, dT.termWeight (i.translation.operation (.total f)) ≤ dS.total f)
    (hq : ∀ q, dT.termWeight (i.translation.operation (.quantity q)) ≤ dS.quantity q) :
    (A.interpretationPullback i).val.HasDegreeBounds dS :=
  (A.interpretationPullback_hasDegreeBounds_iff i dS).2
    (TranslationDegreeAt.of_termWeight i A dS dT hA ht hq)

end SHIGURE.PolynomialRealizations
