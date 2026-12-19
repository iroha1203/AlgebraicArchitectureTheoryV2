import Formal.SHIGURE.Part5.Diagnostics.LocalMiddle
import Formal.SHIGURE.Part5.Diagnostics.CellHomology

/-!
# 定理16.6　局所ファイバーの一次コホモロジーと自由チェインの双対

## Implementation notes

定理16.6 の証明第2段階で各 `Φ_c` に使う同型を定義16.1 のセル系一般に構成する。
同じ閉元への評価を保つため、次元を比較して基底を選ぶ方法を避け、
`Finsupp.llift` を閉元に制限し、微分の像の一致から `Submodule.Quotient.equiv`
で商に降ろす。整数次数の複体とは `cohomologyIso` で接続する。
-/

open CategoryTheory Finsupp

universe u
noncomputable section
namespace SHIGURE.Diagnostic.Image

variable (K : Cells.{u})

/-- 定理16.6 の `liftEquiv` の複体条件。定義16.1 の自由チェインの合成零を双対化する。 -/
theorem cell_dual_zero :
    (K.boundary2 ℚ).dualMap.comp (K.boundary1 ℚ).dualMap = 0 := by
  rw [LinearMap.dualMap_comp_dualMap, K.boundary1_comp_boundary2]
  exact LinearMap.ext fun z => LinearMap.ext fun _ => map_zero z

/-- 定理16.6 の `liftEquiv` の補助同型。定義16.1 の第二微分の双対性から閉元が対応する。 -/
private def liftClosed :
    LinearMap.ker (K.d1 ℚ) ≃ₗ[ℚ] LinearMap.ker (K.boundary2 ℚ).dualMap :=
  (llift ℚ ℚ ℚ K.E).ofSubmodules _ _ (by
    apply le_antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change (K.boundary2 ℚ).dualMap (llift ℚ ℚ ℚ K.E z) = 0
      rw [← K.llift_d1, LinearMap.mem_ker.mp hz, map_zero]
    · intro w hw
      obtain ⟨z,rfl⟩ := (llift ℚ ℚ ℚ K.E).surjective w
      refine ⟨z, ?_, rfl⟩
      change K.d1 ℚ z = 0
      rw [← (llift ℚ ℚ ℚ K.F).map_eq_zero_iff, K.llift_d1]
      exact hw)

/-- 定理16.6 の `liftEquiv` の補題。定義16.1 の第一微分の双対性と頂点上の
`llift` の全射性から、閉元の中で両微分の像が一致する。 -/
private theorem liftClosed_range :
    (LinearMap.range (toClosed (K.d0 ℚ) (K.d1 ℚ) (K.d1_comp_d0 ℚ))).map
        (liftClosed K).toLinearMap =
      LinearMap.range (toClosed (K.boundary1 ℚ).dualMap (K.boundary2 ℚ).dualMap
        (cell_dual_zero K)) := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨llift ℚ ℚ ℚ K.V x, Subtype.ext (K.llift_d0 ℚ x).symm⟩
  · rintro _ ⟨w,rfl⟩
    obtain ⟨x,rfl⟩ := (llift ℚ ℚ ℚ K.V).surjective w
    exact ⟨_, ⟨x,rfl⟩, Subtype.ext (K.llift_d0 ℚ x)⟩

/-- 定理16.6 の局所双対性に使う商表示。構成16.5 の各ファイバーにも適用でき、
複体条件と微分の像の一致は `cell_dual_zero` と `liftClosed_range` で得る。 -/
def liftEquiv : (K.cochains ℚ).homology 1 ≃ₗ[ℚ]
    Middle (K.boundary1 ℚ).dualMap (K.boundary2 ℚ).dualMap (cell_dual_zero K) :=
  (cohomologyIso (K.cochains ℚ) 1).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (liftClosed K) (liftClosed_range K))

/-- 定理16.6 の `liftEquiv` の代表公式。定義16.1 の一次閉元を自由チェインに
線形に延長した汎関数は、第二微分の双対性により再び閉元となる。 -/
theorem liftEquiv_classOf (z : LinearMap.ker (K.d1 ℚ)) :
    liftEquiv K (classOf (K.cochains ℚ) 1 z) =
      cls (K.boundary1 ℚ).dualMap (K.boundary2 ℚ).dualMap (cell_dual_zero K)
        ⟨llift ℚ ℚ ℚ K.E z.val, by
          rw [LinearMap.mem_ker, ← K.llift_d1, LinearMap.mem_ker.mp z.property, map_zero]⟩ := by
  rw [liftEquiv, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, cohomologyIso_classOf]
  rfl

end SHIGURE.Diagnostic.Image
