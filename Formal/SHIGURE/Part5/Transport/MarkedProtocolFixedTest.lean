import Formal.SHIGURE.Part5.Transport.MarkedProtocolLawTest
import Formal.SHIGURE.Part5.Transport.MarkedProtocolEndpoint

/-!
# 構成14.10b　観測値と固定同定の検査

## Implementation notes

同じ二点の図式と条件で印を変えて評価する。固定同定は観測を保つので、
反転による状態の同型を同定として追加することはできない。
-/

open CategoryTheory
universe u v w m v' w' m'
noncomputable section
namespace SHIGURE.Transport.Execution.Marked

namespace Check
open SHIGURE.Transport.Execution.Swap
open SHIGURE.ConstrainedChanges SHIGURE.SemanticChanges SHIGURE.Transport.Solution

/-- 全ての指定頂点で偽だけを許す。 -/
def probe : Probe bits (𝟭 (Type)) := ⟨Set.univ,fun _ => {false}⟩

/-- 同じ恒等記録で印の値により評価条件の成否が変わる。 -/
theorem condition :
    probe.measure (marked false) ∈ probe.condition ∧
    probe.measure (marked true) ∉ probe.condition :=
  ⟨fun _ => rfl,fun h => Bool.false_ne_true (Eq.symm (h ⟨(paths inclusion).obj vertex,trivial⟩))⟩

/-- いずれの印でも記録自体は許容される。 -/
theorem admitted (x : Bool) : allowed (marked x) :=
  allowed_unit (P := 𝟭 (Type)) ⟨good,fun _ => x⟩

/-- 観測を保つ恒等同定と印を持つ始域固定の解。 -/
def solution : probe.Sol .source ⟨good⟩ :=
  conditionalFiberObj _ _ _ _ ⟨marked false,admitted false⟩ (Iso.refl _)
    ⟨probe.measure (marked false),condition.1⟩ rfl

/-- 残る図式と恒等同定で固定する。 -/
def fixedPoint : probe.WithFixed .source ⟨good⟩ (𝟭 _ ⋙ paths inclusion) .target
    ((select inclusion bits).obj good) :=
  ⟨solution,⟨PUnit.unit⟩,Iso.refl _⟩

/-- 同じ観測付き部分図式へのどの固定同定も反転を与えない。 -/
theorem no_flip (i : (select inclusion bits).obj good ≅ (select inclusion bits).obj good) :
    i.hom.left.app vertex false ≠ true := by
  have h : i.hom.left.app vertex false = false :=
    congrFun (NatTrans.congr_app (Over.w i.hom) vertex) false
  exact fun e => Bool.false_ne_true (h.symm.trans e)

/-- 二つの同定を持つ解を制限しても固定部分の値は変わらない。 -/
theorem fixed_value :
    ((probe.fixedSolutions inclusion .source ⟨good⟩ (𝟭 _) .target
      ((select inclusion bits).obj good)).obj fixedPoint).iso.hom.left.app vertex false = false :=
  congrFun (eq_of_heq (probe.fixed_identification inclusion .source ⟨good⟩ (𝟭 _)
    .target ((select inclusion bits).obj good) fixedPoint vertex)) false

end Check

end SHIGURE.Transport.Execution.Marked
