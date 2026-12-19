import Formal.SHIGURE.Part5.Transport.MateFull
import Formal.SHIGURE.Part5.Transport.MateCompare

/-!
# 定理15.2　完全な reading の座標変更と生成比較

## Implementation notes

選んだ順逆の標準射を全て独立に変更する。順方向の比較における一致を第14章の単位・余単位の式で移す。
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

/-- 右随伴の座標比較も構成14.4 で選んだものを用いる。 -/
theorem full_change (P' : FiberLift π p) (Q' : FiberLift π q)
    (S' : FiberLift π s) (T' : FiberLift π t) (K' : FiberLift π (p ≪≫ s))
    (R' : FiberLift π p.symm) (U' : FiberLift π t.symm) :
    ((R.compareIso R').hom ◫ (Q.compareIso Q').hom) ≫
        (fullComparison P' Q' S' T' K' h R' U').hom =
      (fullComparison P Q S T K h R U).hom ≫
        ((S.compareIso S').hom ◫ (U.compareIso U').hom) := by
  rw [fullComparison_hom, fullComparison_hom]
  exact compare (P.equivalence R).toAdjunction (T.equivalence U).toAdjunction
    (P'.equivalence R').toAdjunction (T'.equivalence U').toAdjunction
    _ _ _ _ _ _ (P.counit_compare P' R R') (T.unit_compare T' U U')
    (fullIso_compare P Q S T K h P' Q' S' T' K')

end SHIGURE.Transport.Beck
