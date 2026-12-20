import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Separates

/-!
# 定理20.14　制限込みの観測と十分 Law 族の同時分離

## Implementation notes

同じ二つの比較に対して両方の観測を述べる。幅零のときには支持部分集合が
空集合に限られることと、Law 族が実現ラベルを持たないことを区別する。
-/

namespace SHIGURE.LawSupport.Cycle

open CategoryTheory Diagnostic HomologicalComplex
universe r t j

/-- 定理20.14 で幅零の観測に含まれる支持部分集合は空集合だけ。 -/
theorem only_empty (A : Set (C 0)) : A.ncard ≤ 0 ↔ A = ∅ :=
  Nat.le_zero.trans (Set.ncard_eq_zero (Set.toFinite A))

/-- 定理20.14 の幅零で使える十分 Law 族は実現ラベルを持たない族で尽くされる。 -/
theorem only_empty_labels {L : Type} [Finite L] {W : L → Type t}
    (D : ReadingData.{0,t,j} (Source 0) L W) (h : Sufficient D.value (read 0)) :
    Width (read 0) (read_surj 0) D 0 ↔ IsEmpty (Label D.value) :=
  width_zero_iff _ _ D h

/-- 定理20.14。共通の原始データの二比較が有限幅の両観測で一致し、安全性が異なる。 -/
theorem separation (k : ℕ) (Λ : Type r) [Field Λ] :
    (system k false).observation Λ k = (system k true).observation Λ k ∧
    (∀ (L : Type) [Finite L] (W : L → Type t) (D : ReadingData.{0,t,j} (Source k) L W)
      (h : Sufficient D.value (read k)), Width (read k) (read_surj k) D k →
        Nonempty (Arrow.mk (homologyMap ((system k false).lawMap Λ D h) 1) ≅
          Arrow.mk (homologyMap ((system k true).lawMap Λ D h) 1))) ∧
    (system k false).Safe Λ ∧ ¬ (system k true).Safe Λ :=
  ⟨observation_eq k Λ, fun _ _ _ D h hw => ⟨lawIso Λ D h hw⟩, (separates k Λ).2⟩

end SHIGURE.LawSupport.Cycle
