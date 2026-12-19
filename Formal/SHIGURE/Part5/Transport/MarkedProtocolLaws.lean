import Formal.SHIGURE.Part5.Transport.MarkedProtocolTree
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Fintype.Option

/-!
# 構成14.10b　有限性と第2章の Law

## Implementation notes

形に関する帰納法により各記録の補助成分は有限となる。
許容判定から両端の図式が protocol の全ての Law を満たすことを得る。
-/

open CategoryTheory
universe u
namespace SHIGURE.Transport.Execution.Marked

/-- 任意の形が持つ記録位置の有限性。 -/
theorem finite_slots (s : Shape) : Finite (Slot s) := by
  induction s with
  | leaf => exact inferInstanceAs (Finite Unit)
  | fork a b ha hb =>
    letI := ha
    letI := hb
    exact inferInstanceAs (Finite (Option (Slot a ⊕ Slot b)))

/-- 集合モデルの記録の両端における恒等、合成、観測の Law。 -/
theorem Step.endpoint_laws {V : Type u} [Quiver.{u} V] {O : Paths V ⥤ Type u}
    (x : Step O (𝟭 (Type u))) (h : x.Valid) (n : Protocol.LawName (Paths V)) :
    (Protocol.law n).Holds (Protocol.action (x.src.model h.src)).toStructure ∧
      (Protocol.law n).Holds (Protocol.action (x.dst.model h.dst)).toStructure :=
  ⟨(Protocol.toAction (x.src.model h.src)).property n,(Protocol.toAction (x.dst.model h.dst)).property n⟩

end SHIGURE.Transport.Execution.Marked
