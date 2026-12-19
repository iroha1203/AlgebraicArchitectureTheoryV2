import Formal.SHIGURE.Part5.Transport.EndpointMarked
import Formal.SHIGURE.Part5.Transport.EndpointRelabel

/-!
# 定理15.12　正規化における情報損失集合

## Implementation notes

元の圏で比較が同型なら、逆射も冪等射と可換である。定義15.7 の部分群に全単射を適用し、右端の中心化群の核に戻す。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Endpoint

open Normalization
variable {C : Type u} [Category.{v} C] (P : Marked.Comparison C)

/-- 定理15.12 の仮定を元の圏で検査する。元の比較が可逆なら冪等付き比較も可逆。 -/
theorem comparison_isIso (h : IsIso P.hom.f) : IsIso P.hom := by
  have e : P.left.point.p ≫ P.hom.f = P.hom.f ≫ P.right.point.p := P.hom.comm
  have hinv : P.right.point.p ≫ inv P.hom.f = inv P.hom.f ≫ P.left.point.p := by
    apply (cancel_epi P.hom.f).mp
    rw [← Category.assoc, ← e, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      IsIso.hom_inv_id_assoc]
  exact ⟨⟨⟨inv P.hom.f, hinv⟩, Marked.hom_ext (IsIso.hom_inv_id _),
    Marked.hom_ext (IsIso.inv_hom_id _)⟩⟩

/-- 定理15.12 の端点観測核を定義15.7 の中心化群の核に戻す。 -/
def centralKernel (X : Marked C) : invisible (Marked.observe C) X ≃* (Marked.endpoint X).ker where
  toFun a := ⟨(Marked.centralEquiv X).symm a.val, a.property⟩
  invFun b := ⟨Marked.centralEquiv X b.val, b.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- 定理15.12 の端点観測核から中心化群の核へ戻るときの値。 -/
theorem centralKernel_val (X : Marked C) (a : invisible (Marked.observe C) X) :
    (centralKernel X a).val = (Marked.centralEquiv X).symm a.val := rfl

variable [IsIso P.hom]

/-- 定理15.12 の定義15.7 への適用。適合部分群の正規性を仮定しない。 -/
def markedClassify :
    ((Marked.project P).ker ⧸ markedCompatible P) ≃ (Marked.endpoint P.right).ker :=
  (relabel _ _ (markedPair P) (markedPair_mem P)).trans
    ((classify (Marked.observe C) (asIso P.hom)).trans (centralKernel P.right).toEquiv)

/-- 定理15.12 の定義15.7 への適用を元の正規化の核の代表元で計算する。 -/
theorem markedClassify_apply (a : (Marked.project P).ker) :
    markedClassify P ↑a =
      centralKernel P.right ((markedPair P a).2 *
        (transport (Marked.observe C) (asIso P.hom : P.left ≅ P.right) (markedPair P a).1)⁻¹) := by
  unfold markedClassify
  rw [Equiv.trans_apply, relabel_apply, Equiv.trans_apply]
  exact congrArg (centralKernel P.right)
    (classify_apply (Marked.observe C) (asIso P.hom) (markedPair P a).1 (markedPair P a).2)

/-- 定理15.12 の正規化で、元の比較を保つ変更の剰余類が右端の単位元に対応する。 -/
theorem markedClassify_basepoint :
    markedClassify P ↑(1 : (Marked.project P).ker) = 1 := by
  unfold markedClassify
  rw [Equiv.trans_apply, relabel_apply, map_one, Equiv.trans_apply]
  exact (congrArg (centralKernel P.right) (classify_basepoint (Marked.observe C)
    (asIso P.hom))).trans (map_one (centralKernel P.right))

end SHIGURE.Transport.Endpoint
