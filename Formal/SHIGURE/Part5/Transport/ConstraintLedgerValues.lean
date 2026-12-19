import Formal.SHIGURE.Part5.Transport.ConstraintLedgerFixed
import Formal.SHIGURE.Part5.Transport.ConstraintValues

/-!
# 構成14.10c　台帳の評価を多項式組として読む

## Implementation notes

第8章の六係数をすべて入力に残し、構成14.10c の評価式と値条件を選ぶ。
基礎環は任意とし、同じ二変数の評価を環射に沿う計算と照合する。
-/

open MvPolynomial
universe u
noncomputable section
namespace SHIGURE.Transport.Constraint.Ledger

variable (k : Type u) [CommRing k] {R S : Type u} [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S]

/-- 更新と圧縮の二方向から第一成分を取る多項式組。 -/
def outputs : Fin 2 → MvPolynomial (Fin 6) k := ![X 2, X 4]

/-- 公開量を固定した台帳で更新の第一成分だけを零にする式。 -/
def region : Region k 2 := ⟨{X 0}, ∅⟩

/-- 固定した候補での多項式評価は例8.7の二変数の組に一致する。 -/
theorem evaluate_outputs (x : Fixed R) :
    evaluate (outputs k) x.val.val = ![(evaluation x).1, (evaluation x).2] := by
  funext i
  fin_cases i <;> simp [evaluate, outputs, evaluation]

/-- 多項式等式の解はちょうど台帳の条件を満たす候補である。 -/
theorem locus_iff (x : Fixed R) :
    evaluate (outputs k) x.val.val ∈ (region k).locus R ↔ evaluation x ∈ V R := by
  rw [evaluate_outputs]
  constructor
  · intro h
    have hz := h.1 (X 0) rfl
    rw [aeval_X] at hz
    exact hz
  · intro h
    constructor
    · rintro _ rfl
      rw [aeval_X]
      exact h
    · intro p hp
      exact False.elim hp

/-- 一般の値条件の保存を適用した解と台帳の条件付き解の輸送の一致。 -/
theorem mapConditional_values (b : R →ₐ[k] S) (x : Conditional R) :
    evaluate (outputs k) (mapConditional b.toRingHom x).val.val.val =
      values b.toRingHom (evaluate (outputs k) x.val.val.val) ∧
    values b.toRingHom (evaluate (outputs k) x.val.val.val) ∈ (region k).locus S :=
  ⟨evaluate_map b (outputs k) x.val.val.val, (region k).maps b ((locus_iff k x.val).2 x.property)⟩

end SHIGURE.Transport.Constraint.Ledger
