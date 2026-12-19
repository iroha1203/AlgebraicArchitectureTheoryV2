import Formal.SHIGURE.Part5.Diagnostics.SpecifiedZero
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedResidual
import Formal.SHIGURE.Part5.Operations.GraphReflect

/-!
# 定理16.20　実際の操作と指定値の一致

## Implementation notes

構成16.12 の読取射を整数加群のまま用いる。診断の係数は有理数でも、指定解は各頂点の整数操作である。診断側だけで解くと原始操作での実現が保証されない。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Diagnostic.Specified
open Operation
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)
  {R : L × S → L × S → Prop} (h : Preserves D R) (hk : Simple K)
  (ξ : K.E → Moves R) (p : K.V → Moves R)
  (b : Family.C0 P.visible ℚ)
  (hb : (P.complex ℚ).d 0 1 b = readEdge P h ℚ (mismatch K R ξ p))

include hb in
/-- 定理16.20 の適合式を構成16.12 の比較用の複体に移す。 -/
theorem compatible :
    (Three.complex (integralView P ℚ)).d 0 1 b =
      (F P h ℚ hk).f 1 (raisedClosed (K := K) (mismatch K R ξ p)).val :=
  (integralView_d_zero P ℚ b).trans hb

/-- 定理16.20 の指定類の零性は、構成16.12 の全頂点での実際の補正と指定値の同時実現に同値。 -/
theorem actual_iff :
    obstruction (F P h ℚ hk) (raisedClosed (K := K) (mismatch K R ξ p)) b
      (compatible P h hk ξ p b hb) = 0 ↔
      ∃ n, diff K R n = mismatch K R ξ p ∧ readVertex P h ℚ n = b := by
  rw [obstruction_eq_zero_iff _ _ _ _ (Three.isZero_X _ _ (by decide) (by decide) (by decide))]
  constructor
  · rintro ⟨⟨⟨n⟩,hn,he⟩⟩
    rw [raised_d_zero] at hn
    exact ⟨n,congrArg ULift.down hn,he⟩
  · rintro ⟨n,hn,he⟩
    exact ⟨⟨ULift.up n,by rw [raised_d_zero,hn]; rfl,he⟩⟩

/-- 定理16.20 の指定類が消えると、同じ原始操作で不一致を消し全辺の遷移と指定値を実現できる。 -/
theorem actual_execute (hz : obstruction (F P h ℚ hk)
    (raisedClosed (K := K) (mismatch K R ξ p)) b (compatible P h hk ξ p b hb) = 0) :
    ∃ n, readVertex P h ℚ n = b ∧ (∀ v, act R (p v) (restore R n v) = (p+n) v) ∧
      mismatch K R ξ (p+n) = 0 ∧
      ∀ e, transition K R ξ (K.s e) (K.t e) ((p+n) (K.s e)) = (p+n) (K.t e) := by
  obtain ⟨n,hn,he⟩ := (actual_iff P h hk ξ p b hb).mp hz
  obtain ⟨ha,hm,_⟩ := repair_read P h ℚ ξ p n hn
  exact ⟨n,he,ha,hm,(diff_eq_mismatch_iff K R ξ p hk n).mp hn⟩

variable (hc : Complete D R)
  (hvis : ∀ f : K.E, ¬ (graph K).IsBridge (ends K f) →
    ∀ a : Label D.value, ∃ i : (P.visible a).E, i.val = f)

include hb hvis hk in
/-- 定理16.20 の通常解を定理16.13 の関係完全性と非橋辺可視性から得る。
適合式が診断の消滅を与えるので、全域森で構成した補正が使える。 -/
theorem ordinary :
    (Three.complex (raised.{u,v,z} K R)).d 0 1
      (ULift.up (correction P h hc (mismatch K R ξ p))) =
        (raisedClosed (K := K) (mismatch K R ξ p)).val := by
  have hd : diag P h ℚ hk ξ p = 0 := by
    rw [diag_eq_visibleClass,visibleClass_zero]
    exact ⟨b,hb⟩
  rw [raised_d_zero,diff_correction P h hc hk hvis ξ p hd]
  rfl

/-- 定理16.20 の指定解の判定。定理16.13 により実際の不一致を消せても、
指定値の実現には全域森からの通常解による残差の消滅が必要十分。 -/
theorem actual_residual_iff :
    residual (F P h ℚ hk) (raisedClosed (K := K) (mismatch K R ξ p)) b
      (compatible P h hk ξ p b hb) (ULift.up (correction P h hc (mismatch K R ξ p)))
      (ordinary P h hk ξ p b hb hc hvis) = 0 ↔
      ∃ n, diff K R n = mismatch K R ξ p ∧ readVertex P h ℚ n = b := by
  rw [residual_eq_zero_iff,actual_iff P h hk ξ p b hb]

end SHIGURE.Diagnostic.Specified
