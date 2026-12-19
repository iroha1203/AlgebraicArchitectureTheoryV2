import Formal.SHIGURE.Part5.Transport.EndpointKernel

/-!
# 定理15.12　端点観測核の表示を変えたときの左剰余類

## Implementation notes

定義15.7 の正規化の核と、冪等射を付けた圏の端点観測核の直積との間で
左剰余類を移す。適合核は正規とは限らないため、商群の同型を作る
`QuotientGroup.congr` の代わりに左剰余類の同値関係に `Quotient.congr` を適用する。
-/

namespace SHIGURE.Transport.Endpoint

variable {A B : Type*} [Group A] [Group B]
  (S : Subgroup A) (T : Subgroup B) (e : A ≃* B) (h : ∀ a, a ∈ S ↔ e a ∈ T)

/-- 定理15.12 を定義15.7 に適用するための同値。
`e` は観測核の二つの表示の同型、`h` は両表示で適合部分群を定める可換条件の一致。 -/
def relabel : (A ⧸ S) ≃ (B ⧸ T) :=
  Quotient.congr e.toEquiv fun x y => by
    change QuotientGroup.leftRel S x y ↔ QuotientGroup.leftRel T (e x) (e y)
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, h, map_mul, map_inv]

/-- 定理15.12 の `relabel` の代表元公式。適合条件を保ち反映する核の同型を
代表元に作用させることで、定義15.7 の表示での分類写像を計算できる。 -/
theorem relabel_apply (a : A) : relabel S T e h ↑a = ↑(e a) := rfl

end SHIGURE.Transport.Endpoint
