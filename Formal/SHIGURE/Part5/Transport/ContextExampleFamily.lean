import Formal.SHIGURE.Part5.Transport.ContextExampleChange
import Formal.SHIGURE.Part5.Transport.ContextAligned

/-!
# 定理14.10　二文脈の解族の擬自然変換

## Implementation notes

始域と終域に共通の二点の例を全比較に対する定理に渡す。
-/

open CategoryTheory SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges
noncomputable section
namespace SHIGURE.Transport.Solution.Varying

variable (p : EndpointChoice)

/-- 一つの葉だけを持つ恒等輸送の値写像。 -/
def tree : Formula.Values.{0,0,0,0} (Codiscrete Bool) :=
  .node ((Functor.const _).obj Bool) ((Functor.const _).obj Bool)
    (fun _ => id) (n := 0) Fin.elim0

/-- 二つの文脈で共通に選んだ値写像と葉の整合性。 -/
theorem aligned :
    Formula.Aligned (X := (system p).Marked) (Y := (system p).Marked)
      (E := (system p).E) (E' := (system p).E)
      (fun f => ((system p).move (read p) f).marked)
      (fun f => ((system p).move (read p) f).marked)
      (fun a => ((action p (fun _ => id)).across (read p) (read p) a).marked)
      (read p) (read p) (fun _ => id) tree :=
  .leaf (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- 底の非恒等射を含む二文脈で構成8.8 の擬自然変換を得る。 -/
def comparison :
    FamilyComparison ((system p).family (read p) (preserves p))
      ((system p).family (read p) (preserves p)) :=
  (action p (fun _ => id)).alignedComparison (read p) (read p)
    (aligned p) (fun _ {_} _ => Set.mem_univ _)
    (fun f => (test p f).1.endpoint) (fun f => (test p f).1.fixed)

end SHIGURE.Transport.Solution.Varying
