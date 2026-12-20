import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Potential

/-!
# 定理20.14　道と閉路の真部分集合での一次消滅

## Implementation notes

欠けた辺の場所は道側では固定、真部分集合の場合は支持範囲から決まる。
可視グラフの連結成分を外から与えず、各辺関数に対して頂点原始元を構成する。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic
universe r
variable {k : ℕ} {A : Set (C k)} (Λ : Type r) [Field Λ]

/-- 定理20.14 の道側では a₀ が存在しないため一周の条件は不要。 -/
theorem path_exact (A : Set (C k)) (z : (fine false A).E → Λ) :
    ∃ x, (fine false A).d0 Λ x = z := by
  apply potential z
  intro h
  exact ((h 0).2.resolve_left (by decide) rfl).elim

/-- 定理20.14 の真部分集合では全ての a_i が可視であることはない。 -/
theorem proper_exact (closed : Bool) (h : A ≠ Set.univ) (z : (fine closed A).E → Λ) :
    ∃ x, (fine closed A).d0 Λ x = z :=
  potential z fun ha => (h (Set.eq_univ_of_forall fun i => (ha i).1)).elim

/-- 定理20.14 の道側は全ての支持部分集合で一次コホモロジーが零。 -/
theorem path_zero (A : Set (C k)) :
    Subsingleton (((fine false A).cochains Λ).homology 1) :=
  h1_zero_of_exact Λ _ (path_exact Λ A)

/-- 定理20.14 の真部分集合では閉路側も道側も一次コホモロジーが零。 -/
theorem proper_zero (closed : Bool) (h : A ≠ Set.univ) :
    Subsingleton (((fine closed A).cochains Λ).homology 1) :=
  h1_zero_of_exact Λ _ (proper_exact Λ closed h)

/-- 定理20.14 の道側は全支持を含めて安全。 -/
theorem path_safe (k : ℕ) : (system k false).Safe Λ := by
  intro A
  exact ⟨fun _ _ _ => (coarse_zero A Λ).elim _ _, fun _ => ⟨0, (path_zero Λ A).elim _ _⟩⟩

/-- 定理20.14 の両比較で、真部分集合の一次比較は同型。 -/
theorem proper_bijective (closed : Bool) (h : A ≠ Set.univ) :
    Function.Bijective ((system k closed).one Λ A) := by
  exact ⟨fun _ _ _ => (coarse_zero A Λ).elim _ _,
    fun _ => ⟨0, (proper_zero Λ closed h).elim _ _⟩⟩

end SHIGURE.LawSupport.Cycle
