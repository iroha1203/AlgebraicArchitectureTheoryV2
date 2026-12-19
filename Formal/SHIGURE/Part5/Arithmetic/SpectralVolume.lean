import Formal.SHIGURE.Part5.Arithmetic.SpectralGram
import Formal.SHIGURE.Part5.Arithmetic.LatticeMeasure

/-!
# 定理C.7　単射による全格子の体積の変化

## Implementation notes

整数基底を `Submodule.equivMapOfInjective` で像に移し、同じ添字の
`Basis.ofZLatticeBasis` で Gram 行列式の公式を適用する。
微分の像が終域全体を張るとは限らないため、像の体積には補題C.6 の
部分格子にも使える `Lattice.volume` を用いる。
-/

open Module Submodule
noncomputable section
namespace SHIGURE.IntegerRegulator

open Lattice

/-- 定理C.7 の体積変換公式。有限次元実内積空間と全格子は補題C.6 で得る
核の直交補と射影格子に対応する。単射性は微分の制限から、像の離散性は
次の次数の整数格子に含まれることから得る。 -/
theorem volume_map_sq_of_injective {U V : Type*} [NormedAddCommGroup U] [NormedAddCommGroup V]
    [InnerProductSpace ℝ U] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]
    (a : U →ₗ[ℝ] V) (ha : Function.Injective a) (L : Submodule ℤ U)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology (L.map (a.restrictScalars ℤ))] :
    volume (L.map (a.restrictScalars ℤ)) ^ 2 = eta a * volume L ^ 2 := by
  let b := finBasis ℤ L
  have hb : ⇑(b.ofZLatticeBasis ℝ L) = fun i => (b i : U) :=
    funext (b.ofZLatticeBasis_apply ℝ L)
  rw [volume_eq_content _ (b.map (equivMapOfInjective (a.restrictScalars ℤ) ha L)),
    volume_eq_content L b]
  simpa only [Basis.map_apply, coe_equivMapOfInjective_apply,
    LinearMap.restrictScalars_apply, hb] using
    content_map_sq_of_injective a ha (b.ofZLatticeBasis ℝ L)

end SHIGURE.IntegerRegulator
