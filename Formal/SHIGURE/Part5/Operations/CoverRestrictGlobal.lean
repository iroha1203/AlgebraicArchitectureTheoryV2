import Formal.SHIGURE.Part5.Operations.CoverLifts
import Formal.SHIGURE.Part5.Operations.CoverGlobal

/-!
# 構成16.12　大域切断から定理12.5 の局所持ち上げへの制限

## Implementation notes

被覆元の頂点値だけでは辺一点への制限が定まる理由を追えない。そこで状態の層の
制限を各交差の原点表示に移し、二段の制限との整合性と頂点での値を別々に示す。
大域の原点や大域切断の存在は仮定しない。
-/

open CategoryTheory
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
open Cech
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M) (h : Simple K)

/-- 構成16.12 の大域状態を定理12.5 の交差上の持ち上げに制限する。
§16.5 の単純性により、遷移 ξ を持つ状態の層に交差ごとの原点表示を使える。 -/
def globalRes (A : Region (star K)) (p : States K ξ ⊤) : (starLifts K ξ h).fiber A :=
  (chart K ξ h A).symm
    ((stateSheaf K ξ).presheaf.map (homOfLE (show regionOpen K A ≤ ⊤ from le_top)).op p)

/-- 構成16.12 の単純グラフ上で、交差の原点表示から切断に戻した
`globalRes` は状態の層の制限写像に一致する。 -/
theorem chart_globalRes (A : Region (star K)) (p : States K ξ ⊤) :
    chart K ξ h A (globalRes K ξ h A p) =
      (stateSheaf K ξ).presheaf.map (homOfLE (show regionOpen K A ≤ ⊤ from le_top)).op p :=
  Equiv.apply_symm_apply _ _

/-- 構成16.12 の `globalRes` の自然性。単純性から得た交差の座標で、
定理12.5 の包含による制限は大域切断からの直接の制限と一致する。 -/
theorem globalRes_nat {A B : Region (star K)} (i : A ≤ B) (p : States K ξ ⊤) :
    (starLifts K ξ h).restrict i (globalRes K ξ h B p) = globalRes K ξ h A p := by
  apply (chart K ξ h A).injective
  rw [starLifts_restrict, chart_affineRes, chart_globalRes, chart_globalRes]
  apply states_ext K ξ
  intro x
  rw [localRes_apply, stateAt_res, stateAt_res]
  rfl

/-- 構成16.12 の `globalRes` を被覆元で読むと、大域切断に対応する頂点族が得られる。
単純性を交差の座標に、頂点順を定理12.5 の零次単体の表示に使う。 -/
theorem globalRes_choices [LinearOrder K.V] (p : States K ξ ⊤) :
    (fun s : Simplex K.V 0 => globalRes K ξ h (overlap (star K) s) p) =
      (vertexEquiv K M).symm (globalEquiv K ξ p).val := by
  funext s a
  obtain ⟨ha⟩ := a
  have hs : Sum.inl (s 0) ∈ (overlap (star K) s).val := by
    rw [overlap_vertex]
    exact (vertex_mem K _ _).mpr rfl
  have he := chart_apply K ξ h (overlap (star K) s)
    (globalRes K ξ h (overlap (star K) s) p) ⟨Sum.inl (s 0), hs⟩
  rw [chart_globalRes, stateAt_res, offset_vertex, add_zero] at he
  rw [vertexEquiv_symm_apply K M _ s ha, globalEquiv_apply]
  exact he.symm

end SHIGURE.Diagnostic.Operation
