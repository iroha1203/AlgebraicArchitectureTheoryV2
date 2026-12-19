import Formal.SHIGURE.Part5.Transport.ReductLineGraphs

/-!
# 構成14.10c　逆元の誤りの特殊化

## Implementation notes

逆元の候補が −1 と 3 の二記録を比較する。いずれも ℤ 上では失敗し、
2 が消える係数環では共に許容される。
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
namespace Lines

/-- 残る担体のベクトルが1である整数上の記録。 -/
def entry (n : ℤ) : Raw (single two) ℤ where
  index := ⟨PUnit.unit⟩
  data := {
    coefficients := fun _ _ => 0
    matrices := fun e => nomatch e.2.2
    parameters := fun _ _ => 1 }
  inverse := fun _ => n

/-- 制限前にも逆元以外の条件は自動的に成立する。 -/
theorem accepts_before {A : Type} [CommRing A] [Algebra ℤ A] {x : Raw (single two) A} :
    valid (single two) x ↔ units x :=
  ⟨units_of_valid,fun h => ⟨(fun _ l => nomatch l),(fun e => nomatch e.2.2),
    (fun e => nomatch e.2.2),(fun e => nomatch e.2.2),(fun r => nomatch r),
    (fun b => nomatch b),(fun n => nomatch n),h⟩⟩

/-- 各特殊化で逆元欄の正しさを直接計算する。 -/
theorem check_entry {A : Type} [CommRing A] [Algebra ℤ A] (b : ℤ →ₐ[ℤ] A) (n : ℤ) :
    units (rawMap (single two) b (entry n)) ↔ b n = 1 := by
  have e (i : two.UnitName) :
      b n * MvPolynomial.aeval (rawMap (single two) b (entry n)).data.coordinates
        (two.unitValue i) = b n := by
    change b n * MvPolynomial.aeval _ (1 : MvPolynomial two.Coordinate ℤ) = b n
    rw [map_one,mul_one]
  exact ⟨fun h => (e ()).symm.trans (h ()),fun h i => (e i).trans h⟩

/-- 整数上の許容部分の正例と負例。 -/
theorem integer : valid (single two) (entry 1) ∧ ¬ valid (single two) (entry (-1)) ∧
    ¬ valid (single two) (entry 3) := by
  have test (n : ℤ) : valid (single two) (entry n) ↔ n = 1 :=
    accepts_before.trans (check_entry (AlgHom.id ℤ ℤ) n)
  exact ⟨(test 1).mpr rfl,mt (test (-1)).mp (by decide),mt (test 3).mp (by decide)⟩

/-- 両者の逆元欄の正しさは全特殊化で一致する。 -/
theorem agree {A : Type} [CommRing A] [Algebra ℤ A] (b : ℤ →ₐ[ℤ] A) :
    units (rawMap (single two) b (entry (-1))) ↔ units (rawMap (single two) b (entry 3)) := by
  rw [check_entry, check_entry, show (3 : ℤ) = 1 + (1 + 1) by decide, map_add, map_add,
    map_neg, map_one, eq_comm (a := 1 + (1 + 1)), left_eq_add, neg_eq_iff_add_eq_zero]


end Lines
end Reduct
end SHIGURE.Transport.Constraint
