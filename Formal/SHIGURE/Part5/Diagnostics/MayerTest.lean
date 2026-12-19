import Formal.SHIGURE.Part5.Diagnostics.MayerRow
import Formal.SHIGURE.Part5.Diagnostics.MayerDelta
import Formal.SHIGURE.Part5.Diagnostics.GlueActualTest

/-!
# 定理16.24　二被覆における比較と連結射

## Implementation notes

実セル交差で値を消す比較に対しても、二つの点を別々に選んだときの射と同じ方法で連結射と錐を作れることを確認する。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}

open CoverExample HomologicalComplex CochainComplex

/-- 定理16.24 の二被覆の退化比較。 -/
def erased :=
  (ofInput input).rowMap (ofInput input) ℚ collapseAll id collapse_compatible collapse_maps
    (input.maps_label input id rfl) Set.univ Set.univ

/-- 定理16.24 の実例。交差で定数1を零に送るので、比較は恒等にはなり得ない。 -/
theorem erased_nonidentity : erased.τ₃ ≠ 𝟙 _ := by
  intro e
  have h := bothFace_zero
  change erased.τ₃.f 2 (fun _ _ => 1) label bothFace = 0 at h
  rw [e] at h
  exact one_ne_zero (α := ℚ) h

/-- 式(16.24b) の連結射はこの退化比較とも可換。 -/
theorem erased_connecting (n : ℤ) :
    let h := (ofInput input).short ℚ Set.univ Set.univ
    connecting h n ≫ homologyMap erased.τ₁ (n+1) =
      homologyMap erased.τ₃ n ≫ connecting h n :=
  connecting_natural _ _ erased n

/-- 定理16.24 の具体例の比較錐。差制限は二座標の双方に適用できる。 -/
theorem erased_cone (n : ℤ) (z : (mappingCone erased.τ₂).X n) :
    let r := ((ofInput input).row ℚ Set.univ Set.univ).g
    Cone.prodEquiv erased.τ₃ n ((coneRow erased).g.f n z) =
      (r.f n (Cone.prodEquiv erased.τ₂ n z).1,
        r.f (n+1) (Cone.prodEquiv erased.τ₂ n z).2) :=
  coneMap_apply _ _ erased.comm₂₃ n z

end SHIGURE.Diagnostic.Gluing
