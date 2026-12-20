import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Compute
import Formal.SHIGURE.Part6.ObservationSufficiency.Coarsening.Identity
import Mathlib.Data.Fintype.Powerset

/-!
# 構成20.8　安全な粗視化と極大安全元の生成

## Implementation notes

個々の商支持部分集合は有限集合として列挙する。安全性の定義での任意の集合との
対応には `safe_iff_finset` を使う。極大性を調べるときは安全な候補表を一度作り、
その中でだけ分割の包含を比較する。安全性の単調性を前提とする枝刈りは行わない。
-/

namespace SHIGURE.Coarsening.Table

universe u

variable (M : Table.{u})

/-- 構成20.8 の一つの範囲について式 (20.4) の誘導写像を有理掃き出しで検査する。 -/
def test (R : M.Candidate) (A : Finset R.1.Class) :
    Decidable (Function.Bijective (M.compareH1 R A)) := by
  letI : DecidablePred (· ∈ (A : Set R.1.Class)) :=
    fun t => inferInstanceAs (Decidable (t ∈ A))
  letI : DecidablePred (· ∈ R.1.proj ⁻¹' (A : Set R.1.Class)) :=
    fun t => inferInstanceAs (Decidable (R.1.proj t ∈ A))
  exact Numbering.test _ (M.visibleMap_compatible R A)

/-- 構成20.8 の安全性の有限判定。任意の分割で空範囲を含めた全範囲を走査する。 -/
instance (R : M.Candidate) : Decidable (M.Safe R) :=
  letI : DecidablePred (fun A : Finset R.1.Class =>
    Function.Bijective (M.compareH1 R A)) := M.test R
  decidable_of_iff _ (M.safe_iff_finset R).symm

/-- 構成20.8 の非安全な候補に対する反証。比較の失敗する商支持部分集合をすべて返す。 -/
def failures (R : M.Candidate) : Finset (Finset R.1.Class) :=
  @Finset.filter (Finset R.1.Class) (fun A => ¬ Function.Bijective (M.compareH1 R A))
    (fun A => @instDecidableNot _ (M.test R A)) Finset.univ

/-- `failures` に含まれることと当該範囲での失敗は同値。 -/
theorem mem_failures (R : M.Candidate) (A : Finset R.1.Class) :
    A ∈ M.failures R ↔ ¬ Function.Bijective (M.compareH1 R A) := by
  simp only [failures, Finset.mem_filter, Finset.mem_univ, true_and]

/-- 構成20.8 の安全性判定が失敗するときに限り、反証範囲が生成される。 -/
theorem failures_nonempty (R : M.Candidate) : (M.failures R).Nonempty ↔ ¬ M.Safe R := by
  rw [M.safe_iff_finset, not_forall]
  exact exists_congr fun A => M.mem_failures R A

/-- 構成20.8 の安全な分割の全列挙。 -/
def safeCandidates : Finset M.Candidate := Finset.univ.filter M.Safe

/-- 構成20.8 の安全な候補表の健全性と完全性。 -/
theorem mem_safeCandidates (R : M.Candidate) : R ∈ M.safeCandidates ↔ M.Safe R :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

/-- 構成20.8 の極大安全元の全列挙。 -/
def maximalCandidates : Finset M.Candidate :=
  let s := M.safeCandidates
  s.filter fun R => ∀ Q ∈ s, R ≤ Q → Q ≤ R

/-- 構成20.8 の極大安全元の候補表の健全性と完全性。 -/
theorem mem_maximalCandidates (R : M.Candidate) :
    R ∈ M.maximalCandidates ↔ Maximal M.Safe R := by
  simp only [maximalCandidates, Finset.mem_filter, mem_safeCandidates]
  exact ⟨fun h => ⟨h.1, fun {_} => h.2 _⟩, fun h => ⟨h.1, fun _ hQ => h.2 hQ⟩⟩

/-- 構成20.8 の恒等分割は実際の表に現れる。 -/
theorem bot_mem_safeCandidates : (⊥ : M.Candidate) ∈ M.safeCandidates :=
  (M.mem_safeCandidates _).mpr M.safe_bot

/-- 構成20.8 の有限生成法は必ず少なくとも一つの極大安全元を返す。 -/
theorem maximalCandidates_nonempty : M.maximalCandidates.Nonempty := by
  obtain ⟨R, h⟩ := M.exists_maximal_safe
  exact ⟨R, (M.mem_maximalCandidates R).mpr h⟩

end SHIGURE.Coarsening.Table
