import Formal.SHIGURE.Part5.Transport.CompositionInsert
import Formal.SHIGURE.Part5.Transport.RecordComparison
import Formal.SHIGURE.Part5.Transport.ObservedInterchange

/-!
# 定理14.10　理論変更と完全対応の標準比較

## Implementation notes

定理14.2 の交換比較と命題14.6 の合成比較を合成可能な対の輸送に渡す。
原始比較をもとの順序で与えれば、順を交換した側の自然同型も得られる。
-/

open CategoryTheory SHIGURE.SemanticChanges
universe u v i k b j bh jh ch c
noncomputable section
namespace SHIGURE.Transport.Composition

variable {C : Type u} [Groupoid.{v} C] {D : Type i} [Groupoid.{k} D]
    {B : Type b} [Category.{bh} B] {J : Type j} [Category.{jh} J]

/-- 定理14.2 の比較を挿入した係数変更と理論引き戻しの経路比較。 -/
def interchange (T : CoefficientTheoryFamily.{b,j,bh,jh,ch,c} B J)
    {R S : B} (f : R ⟶ S) {P Q : J} (i : P ⟶ Q)
    {Φ : C ⥤ ChangeGroupoid (T.fiber R Q)} {Ψ : D ⥤ ChangeGroupoid (T.fiber S P)}
    (L : C ⥤ D) (κ : L ⋙ Ψ ≅ Φ ⋙ mapChanges (T.theoryPullback R i ⋙ T.coefficientChange f P)) :
    let G := T.coefficientChange f Q ⋙ T.theoryPullback S i
    let h := insert L _ κ (T.interchange f i)
    multiply Φ ⋙ joinedMap L G h ≅ both L G h ⋙ multiply Ψ :=
  via L _ κ (T.interchange f i)

/-- 命題14.6 の比較で二段の完全対応から直接の完全対応へ移す。 -/
def direct {p : J ⥤ B} {a b c : B} {e : a ≅ b} {f : b ≅ c}
    (F : Exact.FiberLift p e) (G : Exact.FiberLift p f) (H : Exact.FiberLift p (e ≪≫ f))
    {Φ : C ⥤ ChangeGroupoid (p.Fiber a)} {Ψ : D ⥤ ChangeGroupoid (p.Fiber c)}
    (L : C ⥤ D) (κ : L ⋙ Ψ ≅ Φ ⋙ mapChanges (F.functor ⋙ G.functor)) :
    let h := insert L _ κ (F.comparison G H)
    multiply Φ ⋙ joinedMap L H.functor h ≅ both L H.functor h ⋙ multiply Ψ :=
  via L _ κ (F.comparison G H)

end SHIGURE.Transport.Composition
