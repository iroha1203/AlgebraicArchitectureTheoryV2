import Formal.SHIGURE.Part5.Transport.CompleteMovedRoute

/-!
# 系14.10a　新しい座標での解と係数変更

## Implementation notes

四辺の原始式の可換性を導き、定理14.10 の比較を適用する。
固定した同定と出力条件は両方とも縦の関手に含む。
-/

open CategoryTheory CategoryTheory.Limits SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v i k w u' v' i' k' w' s t a b s' t' a' b' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete.Reindex
variable {X : Stage.{u,v,i,k,w}} {Y : Stage.{u',v',i',k',w}}
    {C : Type s} [Groupoid.{t} C] {M : Type a} [Category.{b} M]
    {D : Type s'} [Groupoid.{t'} D] {N : Type a'} [Category.{b'} N]
    {T : X.C ⥤ C} {U : C ⥤ X.C} (h : T ⋙ U ≅ 𝟭 X.C) (F : X.M ⥤ M)
    {S : Y.C ⥤ D} {V : D ⥤ Y.C} (k : S ⋙ V ≅ 𝟭 Y.C) (G : Y.M ⥤ N)
    {A B : Type w} (j : X.E ≃ A) (l : Y.E ≃ B)
    (f : Route X Y) {L : M ⥤ N} (σ : f.B ⋙ G ≅ F ⋙ L)
variable [e : (lift h F).IsEquivalence] [d : (lift k G).IsEquivalence]
    (r : Evaluation.Layout.{_,_,w,w} X.t) (q : Evaluation.Layout.{_,_,w,w} Y.t)
    (R : Test X.E) (Q : Test Y.E)

/-- 記録と値を完全対応で移す経路。 -/
abbrev horizontal := across h F j (moved h F j r) (R.move j).holds

/-- 横辺で各読み取りと条件が保存される。 -/
theorem valid (hr : R.holds = X.V) : (horizontal h F j r R).Valid := by
  refine ⟨Evaluation.respects (lift h F).asEquivalence X.t r j,?_⟩
  intro x hx
  exact (R.move_iff j x).mpr (hr.symm ▸ hx)

/-- 解族での二経路を結ぶ定理14.10 の同型。 -/
def solutionIso (hf : f.Valid) (hr : R.holds = X.V) (hq : Q.holds = Y.V) :
    f.run hf ⋙ (horizontal k G l q Q).run (valid k G l q Q hq) ≅
      (horizontal h F j r R).run (valid h F j r R hr) ⋙
        (change h F k G j l f σ r q R Q).run (change_valid h F k G j l f σ r q R Q hf hr hq) :=
  Route.squareIso hf (valid k G l q Q hq) (valid h F j r R hr)
    (change_valid h F k G j l f σ r q R Q hf hr hq)
    (commutes h F k G j l (moved h F j r) (R.move j).holds
      (moved k G l q) (Q.move l).holds f σ)

end SHIGURE.Transport.Solution.Complete.Reindex
