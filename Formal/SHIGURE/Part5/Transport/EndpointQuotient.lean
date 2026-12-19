import Formal.SHIGURE.Part5.Transport.EndpointKernel

/-!
# 定理15.12　適合部分群のグラフ表示による左剰余類の分類

## Implementation notes

端点観測核 `A = K_X`、`B = K_Y` と制限された共役同型 `T` を群論の入力に取る。
適合部分群は非正規になり得るので商群の準同型は使わず、mathlib の左剰余類集合に
本文の式を降ろす。剰余類の等号判定が順写像の代表元独立性と単射性を同時に与える。
-/

namespace SHIGURE.Transport.Endpoint

variable {A B : Type*} [Group A] [Group B] (T : A ≃* B)

/-- 定理15.12 の端点核の同型 `T` に対する `graphQuotient` の等号判定。
右からグラフの元を掛けて移り合う条件を、終点の核の等式で表す。 -/
theorem graph_mk_eq_iff (x y : A × B) :
    (x : (A × B) ⧸ T.toMonoidHom.graph) = ↑y ↔
      x.2 * (T x.1)⁻¹ = y.2 * (T y.1)⁻¹ := by
  rw [QuotientGroup.eq, MonoidHom.mem_graph]
  change T (x.1⁻¹ * y.1) = x.2⁻¹ * y.2 ↔ _
  rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, eq_mul_inv_iff_mul_eq]

/-- 定理15.12 の全単射 Ψ。端点核の同型 `T` のグラフを適合部分群として用いる。 -/
def graphQuotient : ((A × B) ⧸ T.toMonoidHom.graph) ≃ B where
  toFun := Quotient.lift (fun x : A × B => x.2 * (T x.1)⁻¹)
    (fun x y h => (graph_mk_eq_iff T x y).mp (Quotient.sound h))
  invFun y := ↑((1 : A), y)
  left_inv q := by
    refine QuotientGroup.induction_on q fun x => ?_
    apply (graph_mk_eq_iff T (1, x.2 * (T x.1)⁻¹) x).mpr
    simp
  right_inv y := by
    change y * (T 1)⁻¹ = y
    simp

/-- 定理15.12 の `graphQuotient` を端点核の代表元に適用する公式。 -/
theorem graphQuotient_apply (a : A) (b : B) :
    graphQuotient T ↑(a, b) = b * (T a)⁻¹ := rfl

/-- 定理15.12 の `graphQuotient` の逆写像は始点成分が単位元の代表元を取る。 -/
theorem graphQuotient_symm_apply (y : B) :
    (graphQuotient T).symm y = ↑((1 : A), y) := rfl

/-- 定理15.12 の端点核の同型に対する `graphQuotient` は基点を単位元へ送る。 -/
theorem graphQuotient_basepoint : graphQuotient T ↑(1 : A × B) = 1 := by
  simpa using graphQuotient_apply T 1 1

end SHIGURE.Transport.Endpoint
