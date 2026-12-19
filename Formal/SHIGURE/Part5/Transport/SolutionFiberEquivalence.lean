import Formal.SHIGURE.Part5.Transport.SolutionFiber
import Formal.SHIGURE.Part5.Transport.SolutionEvaluationEquivalence
import Formal.SHIGURE.Part4.DoubleDescent.MarkedDescentEquivalence

/-!
# 定理14.10　評価の反映から解族の圏同値へ

## Implementation notes

第4部で証明した同定付き記録の持ち上げを使い、次に構成8.8 の
評価条件で制限する。値の反映は実際の評価値でのみ必要となる。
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

/-- 固定した端点に関して必要なのは充満忠実性までである。 -/
theorem transport_equivalence [L.IsEquivalence] [B.Full] [B.Faithful]
    (reflect : ∀ x, j (t.eval x) ∈ V' → t.eval x ∈ V) :
    (transport h v).IsEquivalence := by
  letI := MarkedDescent.isEquivalence e δ
  refine evaluation_equivalence (endpointFiberMap L B e a a' δ)
    (transport h v) (Iso.refl _) ?_
  intro x hx
  apply reflect
  rwa [← h.eval_map, ← Formula.evaluation_obj]

end SHIGURE.Transport.Solution
