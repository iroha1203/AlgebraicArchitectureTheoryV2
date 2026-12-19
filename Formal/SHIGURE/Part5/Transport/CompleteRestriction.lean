import Formal.SHIGURE.Part5.Transport.CompleteReading
import Formal.SHIGURE.Part5.Transport.ContextPaste

/-!
# 系14.10a　宣言制限と係数変更に対する各型の式

## Implementation notes

輸送先の縦の作用を、元の作用を各端の名前と座標で書き直して作る。
各型の式から全候補と証人の式が従う。忘れる宣言については逆写像を要求しない。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
universe u v w z i k i' k' m n
noncomputable section
namespace SHIGURE.Transport.Solution.Complete
namespace Coordinates

variable {S : RuleShape.{u}} {A B D : RuleData.{u,v} S}
    (X : Coordinates A) (Y : Coordinates B) (Z : Coordinates D)
    (f : RuleMap A B) (g : RuleMap B D)

/-- 新しい座標での制限または係数変更。 -/
def vertical : RuleMap X.target Y.target :=
  Typed.chain X.backward (Typed.chain f Y.forward)

/-- 同じ型の成分の抽出と値の写像は両端の座標変換と整合する。 -/
theorem commutes : Typed f Y.forward X.forward (X.vertical Y f) where
  data i x := congrArg (fun y => Y.t i (f.onData i y)) ((X.t i).symm_apply_apply x).symm
  parameter r x := congrArg (fun y => Y.p r (f.onParameter r y)) ((X.p r).symm_apply_apply x).symm

/-- 全ての入力について、生成記録の評価も元の制限から計算できる。 -/
theorem candidate {i : S.TypeName} (x : RuleCandidate A i) :
    ((X.vertical Y f).candidate (X.forward.candidate x)).eval =
      Y.t i (f.onData i x.eval) := by
  rw [← (X.commutes Y f).candidate,Y.forward.eval_candidate,f.eval_candidate]
  rfl

/-- 二段階の変更の貼り合わせ。 -/
theorem paste : Typed (Typed.chain f g) Z.forward X.forward
    (Typed.chain (X.vertical Y f) (Y.vertical Z g)) :=
  Typed.paste (X.commutes Y f) (Y.commutes Z g)

/-- 宣言を選ぶ関数に沿う原始入力の抽出と成分ごとの座標変換。 -/
theorem select {I J : Type i} (r : J → I) {U V : I → Type v}
    (e : ∀ i, U i ≃ V i) (x : ∀ i, U i) :
    Equiv.piCongrRight (fun j => e (r j)) (fun j => x (r j)) =
      (fun j => Equiv.piCongrRight e x (r j)) := rfl

/-- 縦の恒等を各型の逆写像で共役しても恒等になる。 -/
theorem vertical_id : X.vertical X (Typed.identity A) = Typed.identity X.target := by
  apply RuleMap.ext
  · exact funext fun i => funext fun x => (X.t i).apply_symm_apply x
  · exact funext fun r => funext fun x => (X.p r).apply_symm_apply x

/-- 中間の記録とパラメータの座標を消して二段階を一度に運ぶ。 -/
theorem vertical_comp : Typed.chain (X.vertical Y f) (Y.vertical Z g) =
    X.vertical Z (Typed.chain f g) := by
  apply RuleMap.ext
  · exact funext fun i => funext fun x => congrArg (fun t => Z.t i (g.onData i t))
      ((Y.t i).symm_apply_apply (f.onData i ((X.t i).symm x)))
  · exact funext fun r => funext fun x => congrArg (fun t => Z.p r (g.onParameter r t))
      ((Y.p r).symm_apply_apply (f.onParameter r ((X.p r).symm x)))

variable [Groupoid.{w} (A.Data S.outputType)] [Groupoid.{w} (B.Data S.outputType)]
    {W : Witness S} {H : Rules.{u,v,w,z} A W} {K : Rules.{u,v,w,z} B W}
    (r : Reading H K) (Q : ∀ i, Test (A.Data i)) (hQ : ∀ i, (Q i).holds = H.Q i)
    (P : ∀ i, Test (B.Data i)) (hP : ∀ i, (P i).holds = K.Q i)

include hQ hP in
/-- 縦の変更も目標で書き直した許容条件を保つ。 -/
theorem preserves (i : S.TypeName) :
    Set.MapsTo ((X.vertical Y r.θ).onData i) (X.acceptable Q i) (Y.acceptable P i) := by
  intro x hx
  have e : X.forward.onData i (X.backward.onData i x) = x := (X.t i).apply_symm_apply _
  exact (Y.accepts K P hP i _).mpr
    (r.preserves i ((X.accepts H Q hQ i _).mp (e.symm ▸ hx)))

/-- 二つの変更順序で得られる記録の証人の全成分の一致。 -/
theorem witnesses (x : A.Data S.outputType) :
    (Y.rules K P hP).witness (Y.forward.onData _ (r.raw.obj x)) =
      (Y.rules K P hP).witness ((X.vertical Y r.θ).onData _ (X.forward.onData _ x)) :=
  congrArg (Y.rules K P hP).witness ((X.commutes Y r.θ).data _ x)

end Coordinates
end SHIGURE.Transport.Solution.Complete
