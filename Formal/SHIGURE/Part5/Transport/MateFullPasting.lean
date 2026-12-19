import Formal.SHIGURE.Part5.Transport.MateFullPaste
import Formal.SHIGURE.Part5.Transport.MatePaste

/-!
# 定理15.2　完全な reading での生成比較の貼り合わせ

## Implementation notes

合成辺は二辺の標準射を合成して持ち上げる。各正方形の対角線と、逆方向の辺には独立な選択を許す。
-/

open CategoryTheory
open SHIGURE.Transport.Exact

noncomputable section
namespace SHIGURE.Transport.Beck

variable {M N : Type*} [Category M] [Category N] {π : M ⥤ N} {a b c d e f : N}
  {p : a ≅ b} {q : a ≅ c} {s : b ≅ d} {t : c ≅ d}
  (P : FiberLift π p) (Q : FiberLift π q) (S : FiberLift π s) (T : FiberLift π t)
  (K : FiberLift π (p ≪≫ s)) (h : p ≪≫ s = q ≪≫ t)
  (R : FiberLift π p.symm) (U : FiberLift π t.symm)

/-- 完全な reading で合成比較を使って得た正方形。 -/
def fullCell : TwoSquare Q.functor P.functor T.functor S.functor :=
  TwoSquare.mk _ _ _ _ (fullIso P Q S T K h).hom

/-- 横に並んだ二正方形の mate と外周の生成比較。 -/
theorem full_h_paste {q' : c ≅ e} {s' : d ≅ f} {t' : e ≅ f}
    (Q' : FiberLift π q') (S' : FiberLift π s') (T' : FiberLift π t')
    (K' : FiberLift π (t ≪≫ s')) (h' : t ≪≫ s' = q' ≪≫ t')
    (L : FiberLift π (p ≪≫ s ≪≫ s')) (U' : FiberLift π t'.symm) :
    (𝟙 R.functor ◫ (Q.sequential Q').hom) ≫
        (fullComparison P (Q.together Q') (S.together S') T' L
          (by rw [← Iso.trans_assoc, h, Iso.trans_assoc, h', Iso.trans_assoc]) R U').hom =
      ((mateEquiv (P.equivalence R).toAdjunction (T.equivalence U).toAdjunction
        (fullCell P Q S T K h)).vComp (mateEquiv (T.equivalence U).toAdjunction
          (T'.equivalence U').toAdjunction (fullCell T Q' S' T' K' h'))).natTrans ≫
        ((S.sequential S').hom ◫ 𝟙 U'.functor) := by
  rw [fullComparison_hom]
  exact h_paste (P.equivalence R).toAdjunction (T.equivalence U).toAdjunction
    (T'.equivalence U').toAdjunction (fullCell P Q S T K h) (fullCell T Q' S' T' K' h')
    _ _ (fullIso_hComp P Q S T K h Q' S' T' K' h' L)

/-- 縦に並んだ二正方形の mate と外周の生成比較。 -/
theorem full_v_paste {p' : b ≅ e} {s' : e ≅ f} {t' : d ≅ f}
    (P' : FiberLift π p') (S' : FiberLift π s') (T' : FiberLift π t')
    (K' : FiberLift π (p' ≪≫ s')) (h' : p' ≪≫ s' = s ≪≫ t')
    (L : FiberLift π ((p ≪≫ p') ≪≫ s')) (R' : FiberLift π p'.symm) (U' : FiberLift π t'.symm)
    (D : FiberLift π (p ≪≫ p').symm) (W : FiberLift π (t ≪≫ t').symm) :
    ((rightIso ((P.equivalence R).toAdjunction.comp (P'.equivalence R').toAdjunction)
      ((P.together P').equivalence D).toAdjunction (P.sequential P')).hom ◫ 𝟙 Q.functor) ≫
        (fullComparison (P.together P') Q S' (T.together T') L
          (by rw [Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc]) D W).hom =
      ((mateEquiv (P'.equivalence R').toAdjunction (T'.equivalence U').toAdjunction
        (fullCell P' S S' T' K' h')).hComp (mateEquiv (P.equivalence R).toAdjunction
          (T.equivalence U).toAdjunction (fullCell P Q S T K h))).natTrans ≫
        (𝟙 S'.functor ◫ (rightIso
          ((T.equivalence U).toAdjunction.comp (T'.equivalence U').toAdjunction)
          ((T.together T').equivalence W).toAdjunction (T.sequential T')).hom) := by
  rw [fullComparison_hom]
  exact v_paste (P.equivalence R).toAdjunction (T.equivalence U).toAdjunction
    (P'.equivalence R').toAdjunction (T'.equivalence U').toAdjunction
    (fullCell P Q S T K h) (fullCell P' S S' T' K' h')
    ((P.together P').equivalence D).toAdjunction ((T.together T').equivalence W).toAdjunction
    (P.sequential P') (T.sequential T') (fullIso_vComp P Q S T K h P' S' T' K' h' L)

end SHIGURE.Transport.Beck
