import Formal.SHIGURE.Part5.Diagnostics.TransCompare
import Formal.SHIGURE.Part5.Diagnostics.ImagePointFiber

/-!
# 例16.7　細側の一次コホモロジーと三辺の周期

## Implementation notes

定理16.6 の比較先はセル系そのもののコホモロジーであり、構成16.2a の周期同型の
定義域はラベル別の診断複体のコホモロジーである。唯一のラベルで頂点と辺の座標を
取ると第一微分が一致するので、類への二つの射影の核を同定する。次元だけで同型を
選ぶと一周の向きと周期の規格化が定まらないため、この同定を通じて周期同型を使う。
-/

noncomputable section
namespace SHIGURE.Diagnostic.Image.Point
open Triangle

/-- 例16.7 の細側の代表。構成16.2a の三角形には面がないので任意の辺関数が閉じる。 -/
def cycleClosed (z : Fin 3 → ℚ) :
    LinearMap.ker ((Triangle.cells.cochains ℚ).d 1 (1 + 1)).hom :=
  ⟨z, by
    change (Triangle.cells.cochains ℚ).d 1 2 z = 0
    funext f
    exact Empty.elim f⟩

/-- 例16.7 の `cycleEquiv` の構成に使う射影。構成16.2a の唯一のラベルで辺を読む。 -/
private def fineClass : Edges ℚ →ₗ[ℚ] (Triangle.cells.cochains ℚ).homology 1 where
  toFun z := classOf (Triangle.cells.cochains ℚ) 1 (cycleClosed (edgeEquiv ℚ z))
  map_add' x y := map_add (classOf (Triangle.cells.cochains ℚ) 1)
    (cycleClosed (edgeEquiv ℚ x)) (cycleClosed (edgeEquiv ℚ y))
  map_smul' r x := map_smul (classOf (Triangle.cells.cochains ℚ) 1) r
    (cycleClosed (edgeEquiv ℚ x))

/-- 例16.7 の `fineClass` の全射性。定義16.1 の代表を構成16.2a の座標で書く。 -/
private theorem fineClass_surjective : Function.Surjective fineClass := by
  intro y
  obtain ⟨z, rfl⟩ := classOf_surjective (Triangle.cells.cochains ℚ) 1 y
  exact ⟨(edgeEquiv ℚ).symm z.val, rfl⟩

/-- 例16.7 の `fineClass` に使う微分の一致。構成16.2a の各頂点は唯一のラベルで可視。 -/
private theorem fine_d (x : Family.C0 input.visible ℚ) :
    Triangle.cells.d0 ℚ (vertexEquiv ℚ x) = edgeEquiv ℚ ((input.complex ℚ).d 0 1 x) := by
  funext i
  rw [Cells.d0_apply, edgeEquiv_d_apply]
  rfl

/-- 例16.7 の `fineClass` の核。構成16.2a の全頂点と全辺の可視性から両側の原始元を移す。 -/
private theorem ker_fineClass : fineClass.ker = (toClass ℚ).ker := by
  ext z
  rw [LinearMap.mem_ker, LinearMap.mem_ker, toClass_apply]
  change classOf (Triangle.cells.cochains ℚ) 1 (cycleClosed (edgeEquiv ℚ z)) = 0 ↔ _
  rw [classOf_eq_zero_iff, classOf_eq_zero_iff]
  change edgeEquiv ℚ z ∈ LinearMap.range ((Triangle.cells.cochains ℚ).d 0 1).hom ↔
    z ∈ LinearMap.range ((input.complex ℚ).d 0 1).hom
  rw [Cells.cochains_d_zero]
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨y, rfl⟩ := (vertexEquiv ℚ).surjective x
    exact ⟨y, (edgeEquiv ℚ).injective ((fine_d y).symm.trans h)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨vertexEquiv ℚ x, fine_d x⟩

/-- 例16.7 の細側の一次コホモロジー。§16.3 の有理係数で構成16.2a の周期同型を移す。 -/
def cycleEquiv : (Triangle.cells.cochains ℚ).homology 1 ≃ₗ[ℚ] ℚ :=
  (fineClass.quotKerEquivOfSurjective fineClass_surjective).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ ker_fineClass ≪≫ₗ
    (toClass ℚ).quotKerEquivOfSurjective (toClass_surjective ℚ) ≪≫ₗ periodEquiv ℚ

/-- 例16.7 の `cycleEquiv` の代表元公式。構成16.2a の巡回順 01、12、20 で三辺を足す。 -/
theorem cycleEquiv_apply (z : Fin 3 → ℚ) :
    cycleEquiv (classOf (Triangle.cells.cochains ℚ) 1 (cycleClosed z)) = z 0 + z 1 + z 2 := by
  obtain ⟨w, rfl⟩ := (edgeEquiv ℚ).surjective z
  change cycleEquiv (fineClass w) = _
  simp only [cycleEquiv, LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply]
  exact (periodEquiv_apply ℚ w).trans (period_eq_sum ℚ w)

end SHIGURE.Diagnostic.Image.Point
