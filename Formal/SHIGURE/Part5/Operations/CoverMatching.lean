import Formal.SHIGURE.Part5.Operations.CoverDifference
import Formal.SHIGURE.Part5.Operations.CoverRestrictGlobal

/-!
# 構成16.12　定理12.5 の貼り合わせ写像の全単射性

## Implementation notes

大域状態の存在を貼り合わせの仮定にすると、非零障害の例を扱えない。局所族の整合条件を遷移の方程式に書き直し、与えられた任意の整合族だけを貼り合わせる。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K) [LinearOrder K.V]

/-- 構成16.12 の状態族の遷移条件は定理12.5 の厳密な整合性と同値。 -/
theorem matches_iff_transition (p : K.V → M) :
    (starLifts K ξ h).Matches ((vertexEquiv K M).symm p) ↔
      ∀ e, p (K.s e) + ξ e = p (K.t e) := by
  rw [(starLifts K ξ h).matches_iff, difference_eq_negative,
    EmbeddingLike.map_eq_zero_iff, funext_iff]
  apply forall_congr'
  intro e
  rw [Pi.zero_apply, neg_eq_zero, sub_eq_zero, add_comm]

/-- 構成16.12 で単純性と実際の層の制限から定理12.5 の全単射条件を解消する。 -/
theorem matching_bijective :
    Function.Bijective ((starLifts K ξ h).matching (globalRes K ξ h) (globalRes_nat K ξ h)) := by
  constructor
  · intro x y he
    have he' : (fun s : Simplex K.V 0 => globalRes K ξ h (overlap (star K) s) x) =
        (fun s : Simplex K.V 0 => globalRes K ξ h (overlap (star K) s) y) :=
      congrArg Subtype.val he
    rw [globalRes_choices,globalRes_choices] at he'
    exact (globalEquiv K ξ).injective (Subtype.ext ((vertexEquiv K M).symm.injective he'))
  · rintro ⟨p,hp⟩
    obtain ⟨q,rfl⟩ := (vertexEquiv K M).symm.surjective p
    let t := (⟨q,(matches_iff_transition K ξ h q).mp hp⟩ :
      {p : K.V → M // ∀ e, p (K.s e) + ξ e = p (K.t e)})
    refine ⟨(globalEquiv K ξ).symm t, Subtype.ext ?_⟩
    exact globalRes_choices K ξ h _

/-- 構成16.12 での定理12.5 の適用。大域状態は状態の層そのものの切断。 -/
theorem specified_zero_iff_global :
    (starLifts K ξ h).specified = 0 ↔ Nonempty (States K ξ ⊤) :=
  (starLifts K ξ h).specified_zero (globalRes K ξ h) (globalRes_nat K ξ h)
    (matching_bijective K ξ h)

end SHIGURE.Diagnostic.Operation
