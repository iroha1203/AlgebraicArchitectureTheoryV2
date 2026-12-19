import Formal.SHIGURE.Part5.Operations.CoverLifts
import Formal.SHIGURE.Part5.Operations.CoverEdgeEquiv

/-!
# 構成16.12　定理12.5 の差の符号

## Implementation notes

定理12.5 の差は後の頂点から制限した値から先の頂点から制限した値を引く。辺の向きと頂点の順序が違う場合もあるため、双方の原点を辺上で計算してから指定辺の向きに変換する。
-/

open CategoryTheory Opposite TopologicalSpace
universe z u
noncomputable section
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z}) {M : Type u} [AddCommGroup M] (ξ : K.E → M)
open Cech
variable (h : Simple K) [LinearOrder K.V]

/-- 構成16.12 の交差辺の任意の点における定理12.5 の局所差。
交差自身の原点は差をとると消える。 -/
theorem difference_at (p : K.V → M) (s : Simplex K.V 1) (x : K.V ⊕ K.E)
    (hx : x ∈ (overlap (star K) s).val) :
    (starLifts K ξ h).difference ((vertexEquiv K M).symm p) s ⟨⟨x,hx⟩⟩ =
      (p (s 1) + offset K ξ (piece (star K) (s 1)) x) -
      (p (s 0) + offset K ξ (piece (star K) (s 0)) x) := by
  let q := (vertexEquiv K M).symm p
  change affineRes K ξ h (face_le _ s 0) (q _) ⟨⟨x,hx⟩⟩ -
    affineRes K ξ h (face_le _ s 1) (q _) ⟨⟨x,hx⟩⟩ = _
  rw [affineRes_apply K ξ h _ _ x hx, affineRes_apply K ξ h _ _ x hx,
    sub_sub_sub_cancel_right]
  dsimp only [q]
  rw [vertexEquiv_symm_apply,vertexEquiv_symm_apply,overlap_vertex,overlap_vertex]
  rfl

/-- 構成16.12 の不一致を辺の向きに戻すと定理12.5 の差はその負となる。
単純性は各非空二重交差で一意の辺を取るために使う。 -/
theorem difference_eq_negative (p : K.V → M) :
    (starLifts K ξ h).difference ((vertexEquiv K M).symm p) =
      edgesEquiv K M h (fun e => -(ξ e + p (K.s e) - p (K.t e))) := by
  rw [edgesEquiv_apply]
  symm
  apply (onPairs_eq_iff K M h _ _).mpr
  intro s a e
  have hs' := offset_source K ξ (piece (star K) (K.s e)) e rfl
  have ht' := offset_target K ξ h (piece (star K) (K.t e)) e rfl
  constructor <;> intro hs ht
  · have hx : Sum.inr e ∈ (overlap (star K) s).val := by
      rw [overlap_pair, ← hs, ← ht, star_inter K h]
      exact Set.mem_singleton _
    rw [difference_at K ξ h p s _ hx, ← hs, ← ht, hs', ht']
    abel
  · have hx : Sum.inr e ∈ (overlap (star K) s).val := by
      rw [overlap_pair, Set.inter_comm, ← hs, ← ht, star_inter K h]
      exact Set.mem_singleton _
    rw [difference_at K ξ h p s _ hx, ← hs, ← ht, hs', ht']
    abel

end SHIGURE.Diagnostic.Operation
