import Formal.SHIGURE.Part5.Diagnostics.DivideStrong
import Formal.SHIGURE.Part5.Diagnostics.DivideSectionSupport
import Formal.SHIGURE.Part5.Diagnostics.DeformRestrict

/-!
# 定理16.22　分割のホモトピーと支持制限

## Implementation notes

中心面を写すときには出現した各辺への face 包含を使う。ホモトピーの二成分は新頂点と c、追加辺と追加面で支持が一致するため、非零係数の名前を特定すればよい。
-/

universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Deformation
variable {K L : Cells.{u}} {T : Type v} {U : Support K T} {W : Support L T}
namespace Division
open scoped Classical
variable (e : K.E)

variable (Λ : Type*) [CommRing Λ] (U : Support K T)
open Finsupp (single single_apply_ne_zero)

/-- 定理16.22 の辺分割の強変形収縮は各基底像の支持包含を満たす。 -/
theorem strong_supported (hu : U.FaceMono) :
    (strong (K := K) e Λ).Supported U (support e U) where
  r := r_supported e Λ U
  s := s_supported e Λ U hu
  h₀ := by
    change Keeps _ _ (h₀ (K := K) e Λ)
    intro x y h
    rw [h₀_single] at h
    cases x
    · have he : y = none := (single_apply_ne_zero.mp h).1
      subst y
      exact Set.Subset.rfl
    · exact (h rfl).elim
  h₁ := by
    change Keeps _ _ (h₁ (K := K) e Λ)
    intro x y h
    rw [h₁_single] at h
    rcases x with _ | (_ | (a | o))
    · exact (h rfl).elim
    · exact (h rfl).elim
    · exact (h rfl).elim
    · change (-single (α := (cells (K := K) e).F) (.inr o) (1 : Λ)) y ≠ 0 at h
      rw [Finsupp.neg_apply,neg_ne_zero] at h
      have he : y = .inr o := (single_apply_ne_zero.mp h).1
      subst y
      exact Set.Subset.rfl

/-- 定理16.22 の辺分割の式(16.22a)を任意の支持部分集合に適用する。 -/
def visible (hu : U.FaceMono) (A : Set T) :
    Strong (U.visible hu A) ((support e U).visible (mono e U hu) A) Λ :=
  (strong (K := K) e Λ).restrict (strong_supported e Λ U hu) hu (mono e U hu) A

end Division

end SHIGURE.Diagnostic.Deformation
