import Formal.SHIGURE.Part5.Transport.MateIso
import Formal.SHIGURE.Part5.Transport.RecordCoherence
import Formal.SHIGURE.Part5.Transport.ExactAdjunction

/-!
# 設定15.1・定理15.2　完全な reading における合成比較と生成比較

## Implementation notes

四辺と直接の持ち上げに独立な標準射を選び、命題14.6 の合成比較を二つ用いる。逆方向の座標も独立に選べる。
-/

open CategoryTheory
open SHIGURE.Transport.Exact
noncomputable section
namespace SHIGURE.Transport.Beck

variable {M N : Type*} [Category M] [Category N] {π : M ⥤ N} {a b c d : N}
  {p : a ≅ b} {q : a ≅ c} {s : b ≅ d} {t : c ≅ d}
  (P : FiberLift π p) (Q : FiberLift π q) (S : FiberLift π s) (T : FiberLift π t)
  (K : FiberLift π (p ≪≫ s))

/-- 完全な reading の二経路を比較する自然同型。 -/
def fullIso (h : p ≪≫ s = q ≪≫ t) :
    Q.functor ⋙ T.functor ≅ P.functor ⋙ S.functor :=
  Q.comparisonOfEq T K h.symm ≪≫ (P.comparison S K).symm

/-- 定理14.5 の順逆の輸送を用いた生成比較の同型。 -/
def fullComparison (h : p ≪≫ s = q ≪≫ t)
    (R : FiberLift π p.symm) (U : FiberLift π t.symm) :
    direct R.functor Q.functor ≅ via S.functor U.functor :=
  iso (P.equivalence R) (T.equivalence U) (fullIso P Q S T K h)

/-- 逆射対の順方向が二随伴から得た mate である。 -/
theorem fullComparison_hom (h : p ≪≫ s = q ≪≫ t)
    (R : FiberLift π p.symm) (U : FiberLift π t.symm) :
    (fullComparison P Q S T K h R U).hom =
      generated (P.equivalence R).toAdjunction (T.equivalence U).toAdjunction
        (fullIso P Q S T K h) := rfl

end SHIGURE.Transport.Beck
