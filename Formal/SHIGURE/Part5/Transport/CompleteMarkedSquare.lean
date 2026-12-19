import Formal.SHIGURE.Part5.Transport.CompleteCommutes

/-!
# 系14.10a　固定同定付き記録の正方形

## Implementation notes

解の条件を課す前に構成8.8 の第一の引き戻しで比較を持ち上げる。
元の記録の比較を変えず、固定同定の条件には二段の経路の式を使う。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v i k w u' v' i' k' w' s t a b s' t' a' b' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Reindex
variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w'}}
    {Z : Stage.{s,t,a,b,m}} {W : Stage.{s',t',a',b',n}}
    {f : Route X Y} {g : Route Y W} {k : Route X Z} {l : Route Z W}
    {q : Route.Comparison (f.thenDo g) (k.thenDo l)} (h : Route.Commutes q)

include h in
/-- 固定同定付き記録での二段の変更は記録の指定比較で結ばれる。 -/
theorem marks (x : EndpointFiber X.P X.a) :
    W.P.map (q.records.hom.app x.fst) ≫
      ((k.marked ⋙ l.marked).obj x).iso.hom = ((f.marked ⋙ g.marked).obj x).iso.hom := by
  have e := h.mark x.fst x.iso
  rw [Route.thenDo_mark,Route.thenDo_mark] at e
  exact e

/-- 固定端点の同定付き記録における宣言制限・係数変更との交換同型。 -/
def markedSquare : f.marked ⋙ g.marked ≅ k.marked ⋙ l.marked :=
  NatIso.ofComponents (fun x => asIso (endpointFiberHom W.P W.a
    (x := (f.marked ⋙ g.marked).obj x) (y := (k.marked ⋙ l.marked).obj x)
    (q.records.hom.app x.fst) (marks h x))) (by
      intro x y u
      apply CategoricalPullback.hom_ext
      · exact q.records.hom.naturality u.fst
      · apply Subsingleton.elim)

end SHIGURE.Transport.Solution.Complete.Reindex
