import Formal.SHIGURE.Part5.Arithmetic.ScopedBases
import Formal.SHIGURE.Part5.Arithmetic.RepairSign
import Formal.SHIGURE.Part5.Arithmetic.ScopedCriterion
import Formal.SHIGURE.Part5.Arithmetic.ScopedReident

/-!
# 構成16.28　有限セルからの算術判定

## Implementation notes

各項の整数基底を正規直交とする実内積を使って、追加の座標を指定せずに第11章の入力から判定を得る。任意の内積に対する同値と実際の修復への復元は同じ複体の一般版を利用する。基底添字の等号判定は古典論から供給する。
-/

open CategoryTheory Module
universe u v w t i j m n s r
noncomputable section
namespace SHIGURE.Ariadne.Integral
open SHIGURE.Exhaustion
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  (L : Layout K) (H : Frame K R) (S : Set L.Candidate)

open scoped Classical
open SHIGURE.IntegerRegulator SHIGURE.Diagnostic
variable (h : K.IsFinite) (r : V → ℕ) (b : ∀ x, Basis (Fin (r x)) ℤ (R.A x))

/-- 構成16.28 の有限セル表示と各頂点の指定整数基底から生成した標準内積。 -/
abbrev metric :=
  Metric.standard (complex L H S) (fun k => Fin (bases L H S h r b k).1)
    (fun k => (bases L H S h r b k).2)

local notation "Cₛ" => complex L H S
local notation "Gₛ" => metric L H S h r b

/-- 構成16.28 の修復判定の法は、元の整数複体の指定微分行列の Gram 行列の非零固有値積。 -/
theorem modulus_two :
    let A := differential Cₛ 2 (Metric.basis Gₛ 1) (Metric.basis Gₛ 2)
    (modulus A : ℝ) = detPrime ((A.transpose * A).map (Int.castRingHom ℝ)) (transpose_mul_self_posSemidef A).1 := by
  exact modulus_eq_detPrime _

/-- 構成16.28 の修復存在の有限判定。固定条件と整合性を持つ第11章の入力だけで適用できる。 -/
theorem generated_repair_iff (e : L.P.Fixed H) (a : H.Coherent) :
    let z := target L H S e a
    let g := modulus (differential Cₛ 2 (Metric.basis Gₛ 1) (Metric.basis Gₛ 2))
    Nonempty (Repair H L S) ↔
      harmonicPart Cₛ 2 (Metric.coord Gₛ 1) (Metric.coord Gₛ 2) (Metric.coord Gₛ 3) z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g → ¬ p ^ (α+1) ∣ g →
        classOf (changeRing Cₛ (ZMod (p ^ α))) 2
          (extendCycle Cₛ 2 (ZMod (p ^ α)) z) = 0 :=
  repair_iff_harmonic_and_residues L H S e a Gₛ

/-- 構成16.28 の再同定の有限判定。第11章の二つの実際の修復を入力に取る。 -/
theorem generated_reident_iff (A B : Repair H L S) :
    let z := difference L H S A B
    let g := modulus (differential Cₛ 1 (Metric.basis Gₛ 0) (Metric.basis Gₛ 1))
    Nonempty (A ⟶ B) ↔
      harmonicPart Cₛ 1 (Metric.coord Gₛ 0) (Metric.coord Gₛ 1) (Metric.coord Gₛ 2) z = 0 ∧
      ∀ p α : ℕ, p.Prime → 0 < α → p ^ α ∣ g → ¬ p ^ (α+1) ∣ g →
        classOf (changeRing Cₛ (ZMod (p ^ α))) 1
          (extendCycle Cₛ 1 (ZMod (p ^ α)) z) = 0 :=
  reident_iff_harmonic_and_residues L H S A B Gₛ

end SHIGURE.Ariadne.Integral
