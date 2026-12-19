import Formal.SHIGURE.Part5.Transport.MateFullId
import Formal.SHIGURE.Part5.Transport.MateIdentity

/-!
# 定理15.2　完全な reading の恒等正方形

## Implementation notes

恒等辺にも任意の標準射を取る。逆方向の同定は恒等随伴との標準同型による。
-/

open CategoryTheory
open SHIGURE.Transport.Exact

noncomputable section
namespace SHIGURE.Transport.Beck

variable {M N : Type*} [Category M] [Category N] {π : M ⥤ N} {a b c d e f : N}
  {p : a ≅ b}(P : FiberLift π p)
  (I : FiberLift π (Iso.refl a)) (J : FiberLift π (Iso.refl b))

/-- 上下の恒等辺を持つ場合の生成比較。 -/
theorem full_h_unit (R : FiberLift π p.symm) (K : FiberLift π (p ≪≫ Iso.refl b)) :
    (𝟙 R.functor ◫ I.identityComparison.inv) ≫
        (fullComparison P I J P K (by rw [Iso.trans_refl, Iso.refl_trans]) R R).hom =
      (TwoSquare.vId R.functor).natTrans ≫ (J.identityComparison.inv ◫ 𝟙 R.functor) := by
  rw [fullComparison_hom]
  exact h_unit (P.equivalence R).toAdjunction _ _ (fullIso_hId P I J K)

/-- 左右の恒等辺を持つ場合の生成比較。 -/
theorem full_v_unit (D : FiberLift π (Iso.refl a).symm) (W : FiberLift π (Iso.refl b).symm)
    (K : FiberLift π (Iso.refl a ≪≫ p)) :
    ((rightIso Adjunction.id (I.equivalence D).toAdjunction I.identityComparison.symm).hom ◫
        𝟙 P.functor) ≫
        (fullComparison I P P J K (by rw [Iso.trans_refl, Iso.refl_trans]) D W).hom =
      (TwoSquare.hId P.functor).natTrans ≫
        (𝟙 P.functor ◫
          (rightIso Adjunction.id (J.equivalence W).toAdjunction J.identityComparison.symm).hom) := by
  rw [fullComparison_hom]
  exact v_unit (I.equivalence D).toAdjunction (J.equivalence W).toAdjunction
    I.identityComparison.symm J.identityComparison.symm (fullIso_vId P I J K)

end SHIGURE.Transport.Beck
