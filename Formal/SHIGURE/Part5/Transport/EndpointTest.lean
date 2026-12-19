import Formal.SHIGURE.Part5.Transport.EndpointKernel
import Formal.SHIGURE.Part5.Transport.MarkedGroupExample

/-!
# 定理15.12　例15.9 の適合する変更と適合しない変更

## Implementation notes

三点の定値冪等射で、像に現れない交換を一方または両方の端点に作用させる。
-/

open CategoryTheory
universe u v w z
noncomputable section
namespace SHIGURE.Transport.Endpoint

open Normalization Normalization.Marked.Triple

/-- 定理15.12 の端点観測核の元。例15.9 の置換は像では恒等。 -/
def exchange : invisible (Marked.observe (Type)) zero :=
  ⟨Marked.centralEquiv zero tau, congrArg Prod.fst (MonoidHom.mem_ker.mp in_kernel)⟩

/-- 定理15.12 の恒等比較で、同じ交換を両端に施すと適合する。 -/
theorem exchange_both : (exchange, exchange) ∈
    compatible (Marked.observe (Type)) (Iso.refl zero) := by
  rw [mem_compatible]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- 定理15.12 の同じ観測核で、片側だけの交換は適合しない。 -/
theorem exchange_one : (exchange, 1) ∉ compatible (Marked.observe (Type)) (Iso.refl zero) := by
  rw [mem_compatible]
  exact incompatible

/-- 定理15.12 の右から適合元を掛けて作る剰余類集合で、片側だけの交換は基点と異なる。 -/
theorem exchange_class :
    ((1 : Pair (Marked.observe (Type)) zero zero) :
      Pair (Marked.observe (Type)) zero zero ⧸ compatible (Marked.observe (Type)) (Iso.refl zero)) ≠
    ↑(exchange, (1 : invisible (Marked.observe (Type)) zero)) := by
  rw [Ne, QuotientGroup.eq, inv_one, one_mul]
  exact exchange_one

end SHIGURE.Transport.Endpoint
