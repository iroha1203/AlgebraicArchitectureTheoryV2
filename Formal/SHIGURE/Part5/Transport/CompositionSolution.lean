import Formal.SHIGURE.Part5.Transport.CompositionComparison
import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 定理14.10　両端の条件付き解の経路族

## Implementation notes

各段階に独立の許容性、同定と評価値を残す。解に付随する意味射の
比較は設定14.9 の指定比較から得る。合成後に評価条件を再検査しなくてよい。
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

/-- 評価条件を満たした段階の元の意味射。 -/
abbrev stageArrow {C : Type u} [Groupoid.{v} C] {Φ : C ⥤ ChangeGroupoid A}
    {p : EndpointChoice} {a : ModelGroupoid A} {E : Type m}
    (t : Solution.Formula (RecordEndpointFiber Φ p a) E) (V : Set E) :
    Fiber t V ⥤ ChangeGroupoid A :=
  Limits.CategoricalPullback.π₁ _ _ ⋙ Limits.CategoricalPullback.π₁ _ _ ⋙ Φ

/-- 一段階における意味射の比較。 -/
def stageIso :
    r.solutions F κ p a h v ⋙ stageArrow t' V' ≅ stageArrow t V ⋙ mapChanges F :=
  NatIso.ofComponents (fun x => κ.app x.fst.fst) (fun f => κ.hom.naturality f.fst.fst)

/-- 定理14.10 の合成可能な対への成分ごとの作用。 -/
abbrev steps : Pair (stageArrow t V) ⥤ Pair (stageArrow t' V') :=
  both _ F (stageIso r F κ p a h v)

/-- 合成記録を同じ読み取りで運ぶ。 -/
abbrev paths : Joined (stageArrow t V) ⥤ Joined (stageArrow t' V') :=
  joinedMap _ F (stageIso r F κ p a h v)

/-- 合成の自然同型。記録には各段階の証人、同定、値が残る。 -/
def compatible : multiply (stageArrow t V) ⋙ paths r F κ p a h v ≅
    steps r F κ p a h v ⋙ multiply (stageArrow t' V') :=
  comparison _ F (stageIso r F κ p a h v)

/-- 比較は輸送した解の対を変えない。 -/
theorem compatible_pair (x : Pair (stageArrow t V)) :
    ((compatible r F κ p a h v).hom.app x).fst = 𝟙 ((steps r F κ p a h v).obj x) :=
  rfl

/-- 任意の解の比較にも順に同じ記録の作用を適用する。 -/
theorem steps_map {x y : Pair (stageArrow t V)} (f : x ⟶ y) :
    ((steps r F κ p a h v).map f).fst.fst.fst.hom = r.comparisons.send f.fst.fst.fst.hom ∧
    ((steps r F κ p a h v).map f).snd.fst.fst.hom = r.comparisons.send f.snd.fst.fst.hom :=
  ⟨r.solutions_map F κ p a h v f.fst,r.solutions_map F κ p a h v f.snd⟩

end SHIGURE.Transport.Composition
