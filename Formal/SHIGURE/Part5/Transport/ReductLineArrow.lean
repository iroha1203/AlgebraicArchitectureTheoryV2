import Formal.SHIGURE.Part5.Transport.ReductLineEntries
import Formal.SHIGURE.Part5.Transport.RestrictionProper

/-!
# 構成14.10c　不許容の二記録の間の比較

## Implementation notes

宣言制限を不許容の相異なる記録間の射に作用させる。係数変更後の両端は許容される。
-/

open CategoryTheory
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.PolynomialRealizations
open SHIGURE.SemanticChanges.CompletionCandidates SHIGURE.Transport.Solution
open SHIGURE.ConstrainedChanges.PolynomialIndexedOriginalDiagrams
open SHIGURE.ConstrainedChanges.PolynomialIndexedCoefficients
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint
variable {k R S U : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing U]
open SHIGURE.SemanticChanges.SetTheory PolynomialSupportedTerminals DeclarationContext PolynomialTotalTerminals
open Restriction Intertwining PolynomialIndexedNativeComparisons
namespace Reduct
open PolynomialSupportedTerminals.OmittedLawQuotient
open RichProperWholeFixture
namespace Lines

/-- 逆元の異なる二つの記録の間の射。 -/
theorem arrow :
    Corresponds (Reduct.original plan) (entry (-1)) (entry 3)
      (Label.identity (single two) ℤ (entry (-1)).index) := by
  refine ⟨?_,?_⟩
  · have h := Intertwining.identity (source ℤ) (entry (-1))
    exact ⟨⟨h.1.primitive,h.1.square,h.1.source,h.1.target,h.1.fixed,h.1.parameter⟩,
      ⟨h.2.primitive,h.2.square,h.2.source,h.2.target,h.2.fixed,h.2.parameter⟩⟩
  · intro A _ _ b
    exact ⟨agree b,accepts_before.trans ((agree b).trans accepts_before.symm)⟩

/-- 両端の逆元の判定を含む制限後の射。 -/
theorem arrow_cut :
    Corresponds (selected plan) (rawSelect plan (entry (-1))) (rawSelect plan (entry 3))
      (labelSelect plan (Label.identity (single two) ℤ (entry (-1)).index)) :=
  qualified_select plan stable arrow

/-- 制限と係数変更の後には二つの記録がともに許容される。 -/
theorem accepted_mod_two :
    valid (smaller plan) (rawMap (smaller plan) properReduction (rawSelect plan (entry (-1)))) ∧
    valid (smaller plan) (rawMap (smaller plan) properReduction (rawSelect plan (entry 3))) := by
  have h : properReduction (-1) = 1 := by
    rw [map_neg,map_one]
    decide
  have u := (check_entry properReduction (-1)).mpr h
  rw [accepts, accepts, units_select, units_select]
  exact ⟨u,(agree properReduction).mp u⟩

end Lines
end Reduct
end SHIGURE.Transport.Constraint
