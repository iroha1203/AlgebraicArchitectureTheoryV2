import Formal.SHIGURE.Part5.Operations.CoverTwist
import Formal.SHIGURE.Part5.Operations.CoverConstant

/-!
# 構成16.12　被覆元上の定数層と遷移

## Implementation notes

被覆元の真部分開集合では辺の値を独立に取れるため、定数層には局所定数関数を用いる。二重交差に制限した二つの局所自明化の差を点ごとに計算し、指定した遷移値を復元する。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K)

variable {U V : Opens (starSpace K)} (v : K.V)

/-- 構成16.12 の被覆元内では、状態の層の切断は局所定数関数に対応する。
単純性で終点から辺への移動量は零となる。 -/
def localChart (h : Simple K) (v : K.V) (i : U ≤ regionOpen K (piece (star K) v)) :
    States K ξ U ≃ LocallyConstant U M :=
  (untwist K ξ h v i).trans (constantEquiv K M U)

/-- 構成16.12 の定数層の表示での各点の値。 -/
theorem localChart_apply (i : U ≤ regionOpen K (piece (star K) v)) (p : States K ξ U) (x : U) :
    localChart K ξ h v i p x = stateAt K ξ p x - offset K ξ (piece (star K) v) x.val :=
  (constantEquiv_apply K M U _ x).trans (untwist_apply K ξ h v i p x)

/-- 構成16.12 の定数層の表示は被覆元内の全ての制限と可換。 -/
theorem localChart_res (i : U ≤ regionOpen K (piece (star K) v)) (j : V ⟶ U)
    (p : States K ξ U) :
    localChart K ξ h v (j.le.trans i) ((stateSheaf K ξ).presheaf.map j.op p) =
      LocallyConstant.comap ((Opens.toTopCat (starSpace K)).map j).hom
        (localChart K ξ h v i p) := by
  change constantEquiv K M V (untwist K ξ h v _ _) = _
  rw [untwist_res,constantEquiv_res]
  rfl

/-- 構成16.12 の二重交差で始点の表示から終点の表示へ移るときのアフィン遷移。 -/
theorem localChart_transition (e : K.E)
    (i : U ≤ regionOpen K (piece (star K) (K.s e)))
    (j : U ≤ regionOpen K (piece (star K) (K.t e))) (p : States K ξ U) (x : U) :
    localChart K ξ h (K.s e) i p x + ξ e = localChart K ξ h (K.t e) j p x := by
  have hx : x.val ∈ star K (K.s e) ∩ star K (K.t e) := ⟨i x.property, j x.property⟩
  rw [star_inter K h, Set.mem_singleton_iff] at hx
  rw [localChart_apply,localChart_apply,hx,offset_source K ξ (piece (star K) (K.s e)) e rfl,
    offset_target K ξ h (piece (star K) (K.t e)) e rfl,sub_add_cancel,sub_zero]

end SHIGURE.Diagnostic.Operation
