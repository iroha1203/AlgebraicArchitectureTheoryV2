import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Overlap
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Forest
import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Single
import Formal.SHIGURE.Part5.Diagnostics.GlobalLocal

/-!
# 例20.15　局所と交差の一次の消滅

## Implementation notes

局所では定理20.14 の真部分集合の計算を使う。実セル交差の二つの
一次は辺の不存在から消える。従って定理16.25 の前提である局所比較の
同型性も、その結論に現れる部分空間 Z の消滅も入力から証明できる。
-/

namespace SHIGURE.LawSupport.Cycle

open Diagnostic Diagnostic.Gluing
universe r
noncomputable section
variable (k : ℕ) (Λ : Type r) [Field Λ]

/-- 例20.15 の粗い側の一領域での H¹ の消滅。 -/
theorem coarse_region_zero (A : Set (C k)) :
    Subsingleton ((((coarseArea k).part A).complex Λ).homology 1) := by
  apply single_zero
  rw [coarse_part]
  exact coarse_zero A Λ

/-- 例20.15 の細かい側の真部分領域での H¹ の消滅。 -/
theorem fine_region_zero (A : Set (C k)) (h : A ≠ Set.univ) :
    Subsingleton ((((fineArea k).part (read k ⁻¹' A)).complex Λ).homology 1) := by
  apply single_zero
  rw [fine_part]
  exact proper_zero Λ true h

/-- 例20.15 の粗い側の実セル交差での H¹ の消滅。 -/
theorem coarse_meet_zero : Subsingleton (((coarseMeet k).complex Λ).homology 1) :=
  single_zero _ Λ (h1_no_edges Λ _ ⟨fun e => Empty.elim e.val⟩)

/-- 例20.15 の細かい側の実セル交差での H¹ の消滅。 -/
theorem fine_meet_zero : Subsingleton (((fineMeet k).complex Λ).homology 1) :=
  single_zero _ Λ (h1_no_edges Λ _ (meet_no_edges k))

/-- 例20.15 の定理16.25 に渡す一領域の一次比較。 -/
abbrev regionalOne (A : Set (C k)) :=
  (fineArea k).comparisonOne (coarseArea k) Λ (collapse k true) (read k)
    (compatible k true) (maps k true) (maps_values k) A

/-- 例20.15 の真部分領域での実際の比較は同型。 -/
theorem regional_bijective (A : Set (C k)) (h : A ≠ Set.univ) :
    Function.Bijective (regionalOne k Λ A) :=
  ⟨fun _ _ _ => (coarse_region_zero k Λ A).elim _ _,
    fun _ => ⟨0, (fine_region_zero k Λ A h).elim _ _⟩⟩

/-- 例20.15 の第一領域での定理16.25 の局所仮定。 -/
theorem left_bijective : Function.Bijective (regionalOne k Λ (leftSet k)) :=
  regional_bijective k Λ _ (left_proper k)

/-- 例20.15 の第二領域での定理16.25 の局所仮定。 -/
theorem right_bijective : Function.Bijective (regionalOne k Λ (rightSet k)) :=
  regional_bijective k Λ _ (right_proper k)

/-- 例20.15 の定理16.25 の部分空間 Z。 -/
abbrev Z :=
  (fineArea k).lostSpace (coarseArea k) Λ (collapse k true) (read k)
    (compatible k true) (maps k true) (maps_values k) (leftSet k) (rightSet k)

/-- 例20.15 の Z は零空間。 -/
theorem lost_zero : Z k Λ = ⊥ :=
  eq_bot_iff.mpr fun x _ => (coarse_meet_zero k Λ).elim x 0

end
end SHIGURE.LawSupport.Cycle
