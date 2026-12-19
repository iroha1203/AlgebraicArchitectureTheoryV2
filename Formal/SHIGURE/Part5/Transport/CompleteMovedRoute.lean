import Formal.SHIGURE.Part5.Transport.CompleteMarkedSquare
import Formal.SHIGURE.Part5.Transport.CompleteValues

/-!
# 系14.10a　縦の変更と全ての評価節

## Implementation notes

文脈の両端で記録と値を完全対応で移す。固定対象を運ぶ同型を
含めて第一の引き戻しに比較を構成し、葉の読み取りに適用する。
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

/-- 横の同定付き記録の関手。 -/
abbrev lift : EndpointFiber X.P X.a ⥤ EndpointFiber (U ⋙ X.P ⋙ F) (F.obj X.a) :=
  endpointFiberMap (F := X.P) (F' := U ⋙ X.P ⋙ F) T F (Functor.isoWhiskerRight h (X.P ⋙ F)) X.a _ (Iso.refl _)

variable [e : (lift h F).IsEquivalence] [d : (lift k G).IsEquivalence]
    (r : Evaluation.Layout.{_,_,w,w} X.t) (q : Evaluation.Layout.{_,_,w,w} Y.t)
    (R : Test X.E) (Q : Test Y.E)

/-- 横辺の同値で移した式。 -/
abbrev moved := Evaluation.move (lift h F).asEquivalence X.t r j

/-- 新しい座標での実際の文脈変更。 -/
abbrev change :=
  down F k G l (moved k G l q) (Q.move l).holds f σ U j (moved h F j r) (R.move j).holds

/-- 元の文脈変更が原始条件を保つ場合、新しい座標でも同じ条件を保つ。 -/
theorem change_valid (hf : f.Valid) (hr : R.holds = X.V) (hq : Q.holds = Y.V) :
    (change h F k G j l f σ r q R Q).Valid := by
  have c := commutes h F k G j l (moved h F j r) (R.move j).holds
    (moved k G l q) (Q.move l).holds f σ
  constructor
  · exact Evaluation.vertical (lift h F).asEquivalence (lift k G).asEquivalence
      (markedSquare c) hf.formula r q j l
  · intro y hy
    obtain ⟨x,rfl⟩ := j.surjective y
    change l (f.j (j.symm (j x))) ∈ (Q.move l).holds
    rw [Equiv.symm_apply_apply,Q.move_iff,hq]
    exact hf.subset (hr ▸ (R.move_iff j x).mp hy)

end SHIGURE.Transport.Solution.Complete.Reindex
