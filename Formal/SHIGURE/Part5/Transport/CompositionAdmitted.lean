import Formal.SHIGURE.Part5.Transport.CompositionComparison
import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 定理14.10　固定端を共有しない合成可能な全ての記録

## Implementation notes

始域・終域のいずれにも共通の固定対象を課さない。許容記録と
中間同定からなる経路族で両段階の証人を読み取り、比較射にも
生記録の作用を適用する。評価付きの解は別途各段階で取れる。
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

/-- 合成可能な任意の二つの許容記録に対する合成比較。 -/
def admittedIso :
    multiply Φ ⋙ joinedMap r.admitted F κ ≅ both r.admitted F κ ⋙ multiply Φ' :=
  comparison r.admitted F κ

/-- 同型展開で保持した二段階から証人を第二、第一の順に取り出す。 -/
def witnesses (H : Rules.{u,v,w,z} R W)
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A} (x : Joined Φ) :
    (Witness.pair W W).Value R :=
  (H.witness x.fst.snd.obj,H.witness x.fst.fst.obj)

/-- 合成した任意の記録を運ぶとき、証人は成分ごとに運ばれる。 -/
theorem witnesses_after (x : Joined Φ) :
    witnesses H' ((joinedMap r.admitted F κ).obj x) =
      (Witness.pair W W).map r.θ (witnesses H x) :=
  Prod.ext (r.witnesses x.fst.snd.obj) (r.witnesses x.fst.fst.obj)

/-- 各段階で読み取りを施してから合成しても同じ証人の順序対を得る。 -/
theorem witnesses_before (x : Pair Φ) :
    witnesses H' ((both r.admitted F κ ⋙ multiply Φ').obj x) =
      (Witness.pair W W).map r.θ (witnesses H ((multiply Φ).obj x)) :=
  Prod.ext (r.witnesses x.snd.obj) (r.witnesses x.fst.obj)

/-- 全ての合成可能な対で両経路の証人が一致し、自然同型は元の対に恒等を与える。 -/
theorem witnesses_agree (x : Pair Φ) :
    witnesses H' ((multiply Φ ⋙ joinedMap r.admitted F κ).obj x) =
      witnesses H' ((both r.admitted F κ ⋙ multiply Φ').obj x) ∧
    ((admittedIso r F κ).hom.app x).fst = 𝟙 ((both r.admitted F κ).obj x) :=
  ⟨(witnesses_after r F κ ((multiply Φ).obj x)).trans (witnesses_before r F κ x).symm,rfl⟩

/-- 許容記録間の任意の二つの比較にも生記録の比較の作用を使う。 -/
theorem witnesses_map {x y : Pair Φ} (f : x ⟶ y) :
    ((multiply Φ ⋙ joinedMap r.admitted F κ).map f).fst.snd.hom =
      r.comparisons.send f.snd.hom ∧
    ((both r.admitted F κ ⋙ multiply Φ').map f).fst.fst.hom =
      r.comparisons.send f.fst.hom :=
  ⟨r.admitted_map f.snd,r.admitted_map f.fst⟩

end SHIGURE.Transport.Composition
