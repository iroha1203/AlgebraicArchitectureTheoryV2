import Formal.SHIGURE.Part5.Transport.CompositionSolution

/-!
# 定理14.10　合成された解の記録の証人と値

## Implementation notes

合成後の証人は第二段階、第一段階の順序対である。
同型展開で表示する意味射の選び方には依存しない。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Composition
open SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : Solution.Reading H H')
    {A : Type i} [Category.{k} A] {A' : Type i'} [Category.{k'} A']
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A}
    {Φ' : AdmissibleGroupoid R' H'.Q ⥤ ChangeGroupoid A'} (F : A ⥤ A')
    (κ : r.admitted ⋙ Φ' ≅ Φ ⋙ mapChanges F)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type m} {E' : Type n} {t : Solution.Formula (RecordEndpointFiber Φ p a) E}
    {t' : Solution.Formula (RecordEndpointFiber Φ' p (F.core.obj a)) E'} {j : E → E'}
    {V : Set E} {V' : Set E'} (h : Formula.Respects (r.marked F κ p a) t t' j)
    (v : Set.MapsTo j V V')

/-- 合成された記録に保持された証人の組。 -/
def ordered (H : Rules.{u,v,w,z} R W)
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A}
    {p : EndpointChoice} {a : ModelGroupoid A}
    {t : Solution.Formula (RecordEndpointFiber Φ p a) E} {V : Set E}
    (x : Joined (stageArrow t V)) : (Witness.pair W W).Value R :=
  (H.witness x.fst.snd.fst.fst.obj,H.witness x.fst.fst.fst.fst.obj)

/-- 各段階を運んでから合成した場合の証人。 -/
theorem ordered_steps (x : Pair (stageArrow t V)) :
    ordered H' ((multiply _).obj ((steps r F κ p a h v).obj x)) =
      (Witness.pair W W).map r.θ (ordered H ((multiply _).obj x)) := by
  exact Prod.ext (r.solutions_witness F κ p a h v x.snd) (r.solutions_witness F κ p a h v x.fst)

/-- 先に合成した場合も、実際の意味射の同定によらず同じ順序対を運ぶ。 -/
theorem ordered_paths (x : Joined (stageArrow t V)) :
    ordered H' ((paths r F κ p a h v).obj x) =
      (Witness.pair W W).map r.θ (ordered H x) := by
  exact Prod.ext (r.solutions_witness F κ p a h v x.fst.snd)
    (r.solutions_witness F κ p a h v x.fst.fst)

/-- 合成の比較の両側で証人の対が成分ごとに一致する。 -/
theorem ordered_agree (x : Pair (stageArrow t V)) :
    ordered H' ((multiply _ ⋙ paths r F κ p a h v).obj x) =
      ordered H' ((steps r F κ p a h v ⋙ multiply _).obj x) :=
  (ordered_paths r F κ p a h v ((multiply _).obj x)).trans (ordered_steps r F κ p a h v x).symm

/-- 両段階の値を、部分集合への所属とともに保持する。 -/
theorem stage_values (x : Joined (stageArrow t V)) :
    ((paths r F κ p a h v).obj x).fst.snd.snd.as.val = j x.fst.snd.snd.as.val ∧
    ((paths r F κ p a h v).obj x).fst.fst.snd.as.val = j x.fst.fst.snd.as.val :=
  ⟨(r.solutions_obj F κ p a h v x.fst.snd).2.2,(r.solutions_obj F κ p a h v x.fst.fst).2.2⟩

end SHIGURE.Transport.Composition
