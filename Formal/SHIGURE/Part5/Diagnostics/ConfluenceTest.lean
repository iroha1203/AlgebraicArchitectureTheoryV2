import Formal.SHIGURE.Part5.Diagnostics.ConfluenceRow
import Formal.SHIGURE.Part5.Diagnostics.GlueTest

/-!
# 命題16.10　同じ面における和集合と交差の正負例

## Implementation notes

定理16.24 の二点が選ぶ同じ面で、増大の直後が差写像になることを確かめる。異なる点の支持を先に交差させると、この面は見えなくなる。
-/

open Finset
open scoped Classical
noncomputable section
namespace SHIGURE.Diagnostic.Confluence
variable {ι Λ T : Type*} [CommRing Λ]

open SHIGURE.Diagnostic.Gluing

/-- 命題16.10 の二値合流。二つの領域が異なる点で同じ面を選ぶ。 -/
theorem pair_blocks :
    blocks (fun i : Bool => ({i} : Set Bool)) (pair.support.f ()) = univ := by
  ext i
  rw [mem_blocks]
  simp [pair, Support.generated_f_vertices]

/-- 命題16.10 の二点が同じ点で面を選ぶことはない。 -/
theorem pair_empty :
    blocks (fun _ : Bool => ({false} ∩ {true} : Set Bool)) (pair.support.f ()) = ∅ := by
  ext i
  rw [mem_blocks]
  simp

/-- 命題16.10 の二値合流で、差制限は二つの領域の順に差を取る。 -/
theorem pair_delta (z : Row (univ : Finset Bool) 1 ℤ) :
    delta (univ : Finset Bool) 1 ℤ z ⟨{false,true},by decide⟩ =
      z ⟨{false},by decide⟩ - z ⟨{true},by decide⟩ := by
  change alt (eval z) {false,true} = _
  rw [alt_eq_sum, Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [show ({false,true} : Finset Bool).erase false = {true} by decide,
    show ({false,true} : Finset Bool).erase true = {false} by decide,
    show (({false,true} : Finset Bool).filter (false < ·)).card = 1 by decide,
    show (({false,true} : Finset Bool).filter (true < ·)).card = 0 by decide,
    pow_one, pow_zero, neg_one_mul, one_mul, add_comm, sub_eq_add_neg]
  exact congrArg₂ (· + ·) (eval_index z ⟨{false},by decide⟩)
    (congrArg Neg.neg (eval_index z ⟨{true},by decide⟩))

end SHIGURE.Diagnostic.Confluence
