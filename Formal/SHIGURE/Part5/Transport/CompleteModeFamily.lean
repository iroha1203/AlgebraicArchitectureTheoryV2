import Formal.SHIGURE.Part5.Transport.CompleteEquivalence
import Formal.SHIGURE.Part5.Transport.ModeFixedCoordinates

/-!
# 系14.10a　実現の座標を選び直した場合の解族

## Implementation notes

構成14.4 の各対象で指定する同型を、全ての構造保存射に対する
`Row.family` の共役関手に渡す。逆向きの関手には逆の原始名による
標準再添字づけを使うので、逆の座標を別途指定する必要がない。
係数の担体そのものを固定するときには担体関手のファイバーを先に取る。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k n m h g s d
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Coordinates

variable {S : RuleShape.{u}} {R : RuleData.{u,v} S} [Groupoid.{w} (R.Data S.outputType)]
    (C : Coordinates R) {W : Witness S} (H : Rules.{u,v,w,z} R W)
    (Q : ∀ i, Test (R.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    {I : Type i} {K : I → Type i} {J : Type k} [Category.{n} J]
    {r : J ⥤ Exact.Base K} {M : Jᵒᵖ ⥤ Cat.{h,g}} (D : Exact.Row r M)
    {b b' : J} {E E' : Type m}

/-- 系14.10a。実現ごとに指定した構成14.4 の座標で両端の解族を運ぶ。
標準表示は各対象で `D.canonical` を選ぶ場合に当たる。 -/
theorem family_equivalent (e : b ≅ b')
    (c : ∀ X : D.projection.Fiber b,
      Exact.Evaluation.Change (D := D.evaluation) X.val (D.atSource e X))
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid (D.projection.Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid (D.projection.Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ ((D.family e c).equivalence (D.standard e.symm))
      p a t l j V).IsEquivalence :=
  C.equivalent H Q hQ Φ _ p a t l j V

/-- 系14.10a。元の係数担体上で恒等の座標を選ぶ場合にも、
解の比較は同じ係数担体を固定した実現圏で計算できる。 -/
theorem fixed_chosen_equivalent {A : Type s} [Category.{d} A]
    (G : Exact.Row.Carrier M A) (N : A) (e : b ≅ b')
    (c : ∀ X : (D.fixedProjection G N).Fiber b,
      D.FixedCoordinates G b' (D.canonical X.val.val (eqToIso X.property ≪≫ e)).obj.fiber)
    (Φ : AdmissibleGroupoid R H.Q ⥤ ChangeGroupoid ((D.fixedProjection G N).Fiber b))
    (p : EndpointChoice) (a : ModelGroupoid ((D.fixedProjection G N).Fiber b))
    (t : Formula (RecordEndpointFiber Φ p a) E) (l : Evaluation.Layout.{_,_,m,m} t)
    (j : E ≃ E') (V : Test E) :
    (C.solutions H Q hQ Φ ((D.fixedChosen G N e c).equivalence (D.fixedStandard G N e.symm))
      p a t l j V).IsEquivalence :=
  C.equivalent H Q hQ Φ _ p a t l j V

end SHIGURE.Transport.Solution.Complete.Coordinates
