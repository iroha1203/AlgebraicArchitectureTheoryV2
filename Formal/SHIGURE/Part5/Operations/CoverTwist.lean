import Formal.SHIGURE.Part5.Operations.CoverChartEquiv

/-!
# 構成16.12　被覆元の開部分上でのアフィン遷移の自明化

## Implementation notes

被覆元の開部分が複数の辺だけからなると、各辺で独立に値を選べるので、
被覆元全体の `chart` のように一つの値で切断を表すことはできない。
被覆元を固定し、その `offset` を開部分の各点で引いて零遷移の切断へ移す。
開部分を縮めても使う原点は同じなので、層の制限と両立する。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K) (v : K.V) {U V : Opens (starSpace K)}
variable (i : U ≤ regionOpen K (piece (star K) v))

/-- 構成16.12 の被覆元上での局所自明化。単純性から終点での移動量が零となり、
被覆元内の任意の開集合で始点と終点の両方の制限が零遷移に移る。 -/
def untwist (h : Simple K) (v : K.V) (i : U ≤ regionOpen K (piece (star K) v)) :
    States K ξ U ≃ States K (fun _ => (0 : M)) U where
  toFun p := ⟨fun x => stateAt K ξ p x - offset K ξ (piece (star K) v) x.val, by
    refine (stateLaw_iff K _ _).mpr fun e he => ⟨fun hs => ?_, fun ht => ?_⟩
    · dsimp only
      rw [(stateAt_law K ξ p e he).1 hs, offset_source K ξ _ e (i hs),
        offset_vertex, add_sub_cancel_right, sub_zero, add_zero]
    · dsimp only
      rw [(stateAt_law K ξ p e he).2 ht, offset_target K ξ h _ e (i ht), offset_vertex]⟩
  invFun q := ⟨fun x => stateAt K _ q x + offset K ξ (piece (star K) v) x.val, by
    refine (stateLaw_iff K ξ _).mpr fun e he => ⟨fun hs => ?_, fun ht => ?_⟩
    · dsimp only
      rw [(stateAt_law K _ q e he).1 hs, offset_source K ξ _ e (i hs), offset_vertex]
    · dsimp only
      rw [(stateAt_law K _ q e he).2 ht, offset_target K ξ h _ e (i ht), offset_vertex]⟩
  left_inv p := states_ext K ξ fun _ => sub_add_cancel _ _
  right_inv q := states_ext K _ fun _ => add_sub_cancel_right _ _

/-- 構成16.12 の単純グラフの被覆元内で `untwist` を評価する式。 -/
theorem untwist_apply (p : States K ξ U) (x : U) :
    stateAt K _ (untwist K ξ h v i p) x =
      stateAt K ξ p x - offset K ξ (piece (star K) v) x.val := rfl

/-- 構成16.12 の同じ被覆元内で `untwist` の逆が遷移を復元する式。 -/
theorem untwist_symm_apply (q : States K (fun _ => (0 : M)) U) (x : U) :
    stateAt K ξ ((untwist K ξ h v i).symm q) x =
      stateAt K _ q x + offset K ξ (piece (star K) v) x.val := rfl

/-- 構成16.12 の被覆元内の任意の開集合の包含について `untwist` は制限と可換。 -/
theorem untwist_res (j : V ⟶ U) (p : States K ξ U) :
    untwist K ξ h v (j.le.trans i) ((stateSheaf K ξ).presheaf.map j.op p) =
      (stateSheaf K (fun _ => (0 : M))).presheaf.map j.op (untwist K ξ h v i p) :=
  states_ext K _ fun _ => rfl

/-- 構成16.12 の同じ被覆元内の開集合の包含について逆の原点移動も制限と可換。 -/
theorem untwist_symm_res (j : V ⟶ U) (q : States K (fun _ => (0 : M)) U) :
    (untwist K ξ h v (j.le.trans i)).symm
      ((stateSheaf K (fun _ => (0 : M))).presheaf.map j.op q) =
      (stateSheaf K ξ).presheaf.map j.op ((untwist K ξ h v i).symm q) :=
  states_ext K ξ fun _ => rfl

end SHIGURE.Diagnostic.Operation
