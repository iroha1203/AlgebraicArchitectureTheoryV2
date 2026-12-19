import Formal.SHIGURE.Part5.Operations.CoverCoeff
import Formal.SHIGURE.Part5.Operations.CoverPairs
import Formal.SHIGURE.Part5.Operations.GraphWeight

/-!
# 構成16.12　辺値から順序付き交差への写像

## Implementation notes

辺の向きを頂点順で上書きすると逆向きの辺における微分の符号が変わるため、進行方向に応じた重みを使う。単純性は非空交差が一つの辺を定めるために用いる。
-/

open CategoryTheory Opposite
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
open Cech
variable (K : Cells.{z}) (M : Type u) [AddCommGroup M]
variable [LinearOrder K.V]

/-- 構成16.12 の辺座標を順序付き交差へ送る。空交差には自動的に唯一の切断をとる。 -/
def onPairs (g : K.E → M) : Cochains (starCoeff K M) 1 :=
  fun s _ => weight K g (s 0) (s 1)

/-- 構成16.12 の順序付き交差での評価。 -/
theorem onPairs_apply (g : K.E → M) (s : Simplex K.V 1)
    (a : (overlap (star K) s).val.Nonempty) :
    onPairs K M g s ⟨a⟩ = weight K g (s 0) (s 1) := rfl

/-- 構成16.12 の非空交差での等式を辺上で確認するための API。 -/
theorem onPairs_eq_iff (h : Simple K) (g : K.E → M) (x : Cochains (starCoeff K M) 1) :
    onPairs K M g = x ↔
      ∀ (s : Simplex K.V 1) (a : (overlap (star K) s).val.Nonempty) (e : K.E),
        (K.s e = s 0 → K.t e = s 1 → g e = x s ⟨a⟩) ∧
        (K.s e = s 1 → K.t e = s 0 → -g e = x s ⟨a⟩) := by
  constructor
  · rintro rfl s a e
    rw [onPairs_apply]
    constructor <;> intro hs ht
    · rw [← hs, ← ht, weight_forward K h]
    · rw [← hs, ← ht, weight_reverse K h]
  · intro hx
    funext s a
    obtain ⟨a⟩ := a
    rw [onPairs_apply]
    obtain ⟨e,⟨hs,ht⟩|⟨hs,ht⟩⟩ := pair_has_edge K s a
    · exact (congrArg₂ (weight K g) hs.symm ht.symm).trans
        ((weight_forward K h _ _).trans ((hx s a e).1 hs ht))
    · exact (congrArg₂ (weight K g) ht.symm hs.symm).trans
        ((weight_reverse K h _ _).trans ((hx s a e).2 hs ht))

/-- 構成16.12 で順序をそろえても辺値の加法を保つ。 -/
theorem onPairs_add (h : Simple K) (g g' : K.E → M) :
    onPairs K M (g + g') = onPairs K M g + onPairs K M g' := by
  apply (onPairs_eq_iff K M h _ _).mpr
  intro s a e
  have hg := (onPairs_eq_iff K M h g _).mp rfl s a e
  have hg' := (onPairs_eq_iff K M h g' _).mp rfl s a e
  change (_ → _ → _ = onPairs K M g s ⟨a⟩ + onPairs K M g' s ⟨a⟩) ∧
    (_ → _ → _ = onPairs K M g s ⟨a⟩ + onPairs K M g' s ⟨a⟩)
  constructor <;> intro hs ht
  · rw [← hg.1 hs ht, ← hg'.1 hs ht, Pi.add_apply]
  · rw [← hg.2 hs ht, ← hg'.2 hs ht, Pi.add_apply, neg_add]

end SHIGURE.Diagnostic.Operation
