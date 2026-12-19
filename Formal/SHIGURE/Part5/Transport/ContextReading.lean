import Formal.SHIGURE.Part5.Transport.ContextRun
import Formal.SHIGURE.Part5.Transport.SolutionReading

/-!
# 設定14.9　規則の輸送を文脈ごとの経路にする

## Implementation notes

許容記録の関手を使った定理14.10 の構成と、制限・係数変更の正方形の辺を
同じ型の上で結び付ける。端点は始域と終域のどちらでもよい。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {R R' : RuleData.{u,v} S}
    [Groupoid.{w} (R.Data S.outputType)] [Groupoid.{w} (R'.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} R W} {H' : Rules.{u,v,w,z} R' W}
    (r : Reading H H')
    {A : Type i} [Category.{k} A] {A' : Type i'} [Category.{k'} A']
    {Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A}
    {Φ' : AdmissibleGroupoid R' H'.Q ⥤ ChangeGroupoid A'} (F : A ⥤ A')
    (κ : r.admitted ⋙ Φ' ≅ Φ ⋙ mapChanges F)
    (p : EndpointChoice) (a : ModelGroupoid A)
    {E : Type m} {E' : Type n} {t : Formula (RecordEndpointFiber Φ p a) E}
    {t' : Formula (RecordEndpointFiber Φ' p (F.core.obj a)) E'} {j : E → E'}
    {V : Set E} {V' : Set E'} (h : Formula.Respects (r.marked F κ p a) t t' j)
    (v : Set.MapsTo j V V')

namespace Reading

/-- 構成8.8 の入力を一つの文脈のデータとする。 -/
def atEnd (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid A)
    (p : EndpointChoice) (a : ModelGroupoid A)
    (t : Formula (RecordEndpointFiber Φ p a) E) (V : Set E) : Stage where
  C := AdmissibleGroupoid R H.Q
  M := ModelGroupoid A
  P := Φ ⋙ p.functor A
  a := a
  E := E
  t := t
  V := V

/-- 読み取りを任意の底での横辺として使う。 -/
def route (j : E → E') :
    Route (atEnd Φ p a t V) (atEnd Φ' p (F.core.obj a) t' V') :=
  ⟨r.admitted,F.core,r.endpoint F κ p,Iso.refl _,j⟩

include h v in
/-- 葉と演算の可換性および条件の保存から横辺の条件を得る。 -/
theorem route_valid : (r.route F κ p a (t := t) (t' := t') (V := V) (V' := V') j).Valid :=
  ⟨h,v⟩

/-- 文脈変更との比較に用いる関手は端点同定を含め定理14.10 の関手そのもの。 -/
theorem route_run :
    (r.route F κ p a j).run (r.route_valid F κ p a h v) = r.solutions F κ p a h v := rfl

end Reading
end SHIGURE.Transport.Solution
