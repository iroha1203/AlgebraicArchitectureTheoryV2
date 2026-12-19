import Formal.SHIGURE.Part5.Transport.ContextTyped

/-!
# 設定14.9(4)　厳密な記録の正方形

## Implementation notes

比較同型が型の等式から得られる場合、その成分を出力型の可換式で固定する。
すべての比較射に対する条件から生記録間の自然同型を構成する。
一般の擬関手表示では指定された比較を使う。
-/

open CategoryTheory SHIGURE.ConstrainedChanges
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Solution

variable {S : RuleShape.{u}} {A B C D : RuleData.{u,v} S}
    [Groupoid.{w} (A.Data S.outputType)] [Groupoid.{w} (B.Data S.outputType)]
    [Groupoid.{w} (C.Data S.outputType)] [Groupoid.{w} (D.Data S.outputType)]
    {W : Witness S} {I : Rules.{u,v,w,z} A W} {J : Rules.{u,v,w,z} B W}
    {K : Rules.{u,v,w,z} C W} {L : Rules.{u,v,w,z} D W}
    (f : Reading I J) (g : Reading J L) (k : Reading I K) (l : Reading K L)
    (h : Typed f.θ g.θ k.θ l.θ)
    (arrows : ∀ {x y : A.Data S.outputType} (m : x ⟶ y),
      g.comparisons.send (f.comparisons.send m) ≫ eqToHom (h.data S.outputType y) =
        eqToHom (h.data S.outputType x) ≫ l.comparisons.send (k.comparisons.send m))

namespace Reading

/-- 生記録上で全比較に対して可換となる自然同型。 -/
def strictSquare : f.raw ⋙ g.raw ≅ k.raw ⋙ l.raw :=
  NatIso.ofComponents (fun x => eqToIso (h.data S.outputType x)) (fun m => arrows m)

/-- 指定された証人の組を取り出しても二経路の結果が一致する。 -/
theorem strict_witness (x : A.Data S.outputType) (h : Typed f.θ g.θ k.θ l.θ) :
    L.witness (g.θ.onData S.outputType (f.θ.onData S.outputType x)) =
      L.witness (l.θ.onData S.outputType (k.θ.onData S.outputType x)) := by
  rw [g.witnesses,f.witnesses,l.witnesses,k.witnesses,h.witnesses]

end Reading
end SHIGURE.Transport.Solution
