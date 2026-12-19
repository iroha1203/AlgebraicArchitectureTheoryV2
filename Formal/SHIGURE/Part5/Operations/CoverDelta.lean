import Formal.SHIGURE.Part5.Operations.CoverEdgeEquiv
import Formal.SHIGURE.Part5.Operations.Actual

/-!
# 構成16.12 の頂点補正と定理12.5 の Čech 微分

## Implementation notes

有限頂点集合に選んだ全順序は定理12.5 の単体を列挙するために用いる。
全ての辺をこの順序で向き付けると実際の遷移の向きが失われるため、
`onPairs_eq_iff` で両向きの差を照合する。高次では単体が存在しても
交差は空なので、各交差で切断の一意性を使う。
-/

open SHIGURE.Cech
universe z u
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) (M : Type u) [AddCommGroup M] [LinearOrder K.V]

/-- 構成16.12 の共通の可換群に対する `vertexEquiv` の計算補題。
定理12.5 の順序付き非空交差で、後の頂点の値から先の頂点の値を引く。 -/
theorem delta_vertex_apply (p : K.V → M) (s : Simplex K.V 1)
    (a : (overlap (star K) s).val.Nonempty) :
    delta (starCoeff K M) 0 ((vertexEquiv K M).symm p) s ⟨a⟩ = p (s 1) - p (s 0) := by
  rw [delta_zero]
  rfl

/-- 構成16.12 の実際の操作群の頂点補正に対し、辺座標の同定は定理12.5 の
微分と可換する。単純性は §16.5 の仮定であり、原始関係のラベル保存は不要。 -/
theorem delta_vertex {S L : Type u} (R : L × S → L × S → Prop) (h : Simple K)
    (p : K.V → Moves R) :
    delta (starCoeff K (Moves R)) 0 ((vertexEquiv K (Moves R)).symm p) =
      edgesEquiv K (Moves R) h (diff K R p) := by
  rw [edgesEquiv_apply]
  symm
  apply (onPairs_eq_iff K (Moves R) h _ _).mpr
  intro s a e
  rw [delta_vertex_apply, diff_apply]
  constructor <;> intro hs ht
  · rw [hs, ht]
  · rw [neg_sub, hs, ht]

/-- §16.5 の三重以上の交差の空性を `overlap_high` から得て、
構成16.12 の共通の可換群で定理12.5 の高次コチェインの一意性を示す。 -/
theorem high_subsingleton (n : ℕ) : Subsingleton (Cochains (starCoeff K M) (n + 2)) :=
  ⟨fun x y => funext fun s =>
    (starCoeff_empty K M _ (overlap_high K s)).elim (x s) (y s)⟩

/-- 構成16.12 で任意の辺値が閉じることを定理12.5 の微分で表す補題。
二次の切断の一意性は `high_subsingleton` から従う。 -/
theorem delta_one_eq_zero (x : Cochains (starCoeff K M) 1) :
    delta (starCoeff K M) 1 x = 0 :=
  (high_subsingleton K M 0).elim _ _

end SHIGURE.Diagnostic.Operation
