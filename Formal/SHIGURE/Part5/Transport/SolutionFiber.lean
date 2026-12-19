import Formal.SHIGURE.Part5.Transport.SolutionFormula
import Formal.SHIGURE.Part3.ConstrainedChanges.ConstrainedFamily

/-!
# 定理14.10　条件付き解の対象と比較射

## Implementation notes

第8章の二重の圏論的引き戻しをそのまま用いる。端点の輸送先の
同定を明示し、端点を文字通り関手の像に選ぶ場合は恒等同型で特殊化する。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v w u' v' w' i k i' k'
noncomputable section
namespace SHIGURE.Transport.Solution

variable {C : Type u} [Groupoid.{v} C] {D : Type u'} [Groupoid.{v'} D]
    {M : Type i} [Category.{k} M] {N : Type i'} [Category.{k'} N]
    {P : C ⥤ M} {P' : D ⥤ N} {L : C ⥤ D} {B : M ⥤ N} {e : L ⋙ P' ≅ P ⋙ B}
    {a : M} {a' : N} {δ : B.obj a ≅ a'}
    {E : Type w} {E' : Type w'} {t : Formula (EndpointFiber P a) E}
    {t' : Formula (EndpointFiber P' a') E'} {j : E → E'} {V : Set E} {V' : Set E'}
    (h : Formula.Respects (endpointFiberMap L B e a a' δ) t t' j)
    (v : Set.MapsTo j V V')

/-- 構成8.8 の条件付き解族。式は同定にも依存できる。 -/
abbrev Fiber {P : C ⥤ M} {a : M} (t : Formula (EndpointFiber P a) E) (V : Set E) :=
  ConditionalFiber P a t.evaluation V

/-- 評価の自然同型を式の可換性から組み立てて制限する。 -/
def transport : Fiber t V ⥤ Fiber t' V' :=
  conditionalFiberMap L B e a a' δ j V V' (fun _ hx => v hx) _ _ (Formula.comparison h)

/-- 端点同定付き記録への射影。 -/
theorem transport_fixed (x : Fiber t V) :
    ((transport h v).obj x).fst = (endpointFiberMap L B e a a' δ).obj x.fst := rfl

/-- 値への作用は最終出力の写像だけで決まる。 -/
theorem transport_value (x : Fiber t V) :
    ((transport h v).obj x).snd.as.val = j x.snd.as.val := rfl

/-- 記録のあらゆる比較に関手を適用する。 -/
theorem transport_map {x y : Fiber t V} (f : x ⟶ y) :
    ((transport h v).map f).fst.fst = L.map f.fst.fst := rfl

/-- 同定の像には両側の比較が挿入される。 -/
theorem transport_iso (x : Fiber t V) :
    ((transport h v).obj x).fst.iso = e.app x.fst.fst ≪≫ B.mapIso x.fst.iso ≪≫ δ := rfl

end SHIGURE.Transport.Solution
