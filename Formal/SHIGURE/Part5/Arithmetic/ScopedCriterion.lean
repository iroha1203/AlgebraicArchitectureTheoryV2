import Formal.SHIGURE.Part5.Arithmetic.ScopedRepair
import Formal.SHIGURE.Part5.Arithmetic.BasedCriterion
import Formal.SHIGURE.Part5.Arithmetic.MetricStandard

/-!
# 構成16.28　整数修復の有限算術判定と操作の復元

## Implementation notes

第11章の固定部分と許可範囲を保つ複体で、面の不一致の負を表す `target` に
定理C.5 を適用する。補題C.4 の法は指定整数基底で計算する。`modulus_eq_detPrime` により
この法は d¹ の転置と d¹ の積の非零固有値の積に等しい。調和射影の内積は
`Metric.standard` を含む任意の選択を許す。整数解を存在証明から選ぶと合同解と
操作の関係が失われるので、`recoverCochain` の値をそのまま `realize` に渡す。
-/

open CategoryTheory
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Diagnostic SHIGURE.IntegerRegulator

variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)
  (e : L.P.Fixed H) (a : H.Coherent)
  (G : SHIGURE.IntegerRegulator.Metric (complex L H S))
  [DecidableEq (G.Index 1)] [DecidableEq (G.Index 2)]

local notation "Cₛ" => complex L H S
local notation "z₂" => target L H S e a
local notation "g₂" => modulus (differential Cₛ 2 (G.basis 1) (G.basis 2))

/-- 構成16.28 の次数 2 の判定。第11章の固定面と 3 セルの整合性から閉元を得る。
定理C.5 の有限整数基底と実内積を G で指定し、添字の等号判定は `Classical.typeDecidableEq` で得られる。 -/
theorem repair_iff_harmonic_and_residues :
    Nonempty (Repair H L S) ↔
      harmonicPart Cₛ 2 (G.coord 1) (G.coord 2) (G.coord 3) z₂ = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g₂ → ¬ p ^ (α + 1) ∣ g₂ →
        classOf (changeRing Cₛ (ZMod (p ^ α))) 2
          (extendCycle Cₛ 2 (ZMod (p ^ α)) z₂) = 0 :=
  (repair_iff L H S e a).trans
    (integral_iff_harmonic_and_residues Cₛ 2 (G.coord 1) (G.coord 2) (G.coord 3)
      (G.basis 1) (G.basis 2) z₂)

variable (x : ∀ p : (modulus (differential (complex L H S) 2 (G.basis 1) (G.basis 2))).primeFactors,
    (changeRing (complex L H S)
      (ZMod (primePart (modulus (differential (complex L H S) 2 (G.basis 1) (G.basis 2))) p))).X 1)
  (h : harmonicPart (complex L H S) 2 (G.coord 1) (G.coord 2) (G.coord 3) (target L H S e a) = 0)
  (hx : ∀ p, let A := ZMod (primePart (modulus (differential (complex L H S) 2
      (G.basis 1) (G.basis 2))) p)
    ((changeRing (complex L H S) A).d 1 2).hom (x p) =
      (extendCycle (complex L H S) 2 A (target L H S e a)).val)

/-- 構成16.28 の復元。定理C.5 の調和射影の零性と各素数冪での合同解から、
第11章の基準操作と同じ固定部分・許可範囲で実際の修復を構成する。 -/
def recoverRepair : Repair H L S :=
  realize L H S e a (recoverCochain Cₛ 2 (G.basis 1) (G.basis 2) z₂ x)
    (recover_of_harmonic Cₛ 2 (G.coord 1) (G.coord 2) (G.coord 3)
      (G.basis 1) (G.basis 2) z₂ x h hx)

/-- 構成16.28 の `recoverRepair` の操作式。定理C.5 の合同解から得た整数補正を
各辺で第11章の式 (11.1) により作用させる。 -/
theorem recoverRepair_op (d : Edge V) :
    (recoverRepair L H S e a G x h hx).op d = R.base d ≫ R.act
      ((edges L H S (recoverCochain Cₛ 2 (G.basis 1) (G.basis 2) z₂ x)).val d) :=
  realize_op L H S e a _ (recover_of_harmonic Cₛ 2 (G.coord 1) (G.coord 2) (G.coord 3)
    (G.basis 1) (G.basis 2) z₂ x h hx) d

end SHIGURE.Ariadne.Integral
