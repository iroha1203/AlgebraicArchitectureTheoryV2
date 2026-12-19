import Formal.SHIGURE.Part5.Transport.MarkedProtocolSolutions

/-!
# 構成14.10b　集合モデルの解族

## Implementation notes

例14.7 の自由実行圏と同じ制限関手を定理14.10 に渡す。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

/-- 集合モデル。印は状態そのもので、観測値も指定された集合の元。 -/
def native {V U : Type u} [Quiver.{u} V] [Quiver.{u} U] (j : U ⥤q V)
    {O : Paths V ⥤ Type u} (d : Probe O (𝟭 (Type u))) (p : EndpointChoice)
    (a : ModelGroupoid (Protocol O)) :
    d.Sol p a ⥤ (d.keep j).Sol p ((restriction (paths j) O).core.obj a) :=
  d.solutions j p a

end SHIGURE.Transport.Execution.Marked
