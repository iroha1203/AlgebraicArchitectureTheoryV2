import Formal.SHIGURE.Part5.Diagnostics.PointActual

/-!
# 例16.7　粗頂点のファイバーと余核の周期

## Implementation notes

粗頂点の上の辺を端点付きで元の辺に戻す。連結射の消滅を使ってその核に周期座標を入れる。
-/

open CategoryTheory CategoryTheory.Limits Finsupp Module
noncomputable section
namespace SHIGURE.Diagnostic.Image
namespace Point

/-- 例16.7 の粗頂点の上には三角形の全辺が一度ずつ現れる。 -/
def fiberEdges : fiber.E ≃ Triangle.cells.E where
  toFun e := e.val
  invFun e := ⟨e,rfl,rfl⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- 例16.7 のファイバーを無面三角形に同定する端点と面の条件。 -/
theorem fiber_triangle :
    IsEmpty fiber.F ∧ ∀ e, vertices (fiber.s e) = Triangle.cells.s (fiberEdges e) ∧
      vertices (fiber.t e) = Triangle.cells.t (fiberEdges e) :=
  ⟨⟨fun f => nomatch (show Empty from f.val)⟩,fiber_ends⟩

/-- 例16.7 の局所ファイバー項の周期同型。 -/
def kernelPeriod : LinearMap.ker (τ collapse compatible) ≃ₗ[ℚ] ℚ :=
  (LinearEquiv.ofBijective (LinearMap.ker (τ collapse compatible)).subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x, by rw [LinearMap.mem_ker,τ_zero]; rfl⟩,rfl⟩⟩).trans
      residualPeriod

/-- 例16.7 の核の周期は適合空間の周期の制限。 -/
theorem kernelPeriod_apply (x : LinearMap.ker (τ collapse compatible)) :
    kernelPeriod x = residualPeriod x.val := rfl

/-- 例16.7 の比較の余核で局所ファイバー項を測る座標は三辺の和。 -/
theorem kernelPeriod_defect (z : Fin 3 → ℚ) :
    kernelPeriod (defectEquiv (Submodule.Quotient.mk
      (classOf (Triangle.cells.cochains ℚ) 1 (cycleClosed z)))) = z 0 + z 1 + z 2 := by
  rw [kernelPeriod_apply, defectEquiv_apply, residualPeriod_apply, cycleEquiv_apply]

end Point

end SHIGURE.Diagnostic.Image
