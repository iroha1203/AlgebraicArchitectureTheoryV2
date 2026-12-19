import Formal.SHIGURE.Part5.Arithmetic.LatticeSection
import Formal.SHIGURE.Part5.Arithmetic.LatticeKernel
import Formal.SHIGURE.Part5.Arithmetic.LatticeIntersection
import Formal.SHIGURE.Part5.Diagnostics.HodgeDecomposition

/-!
# 定理C.7　コサイクル格子と調和レギュレータ

## Implementation notes

微分像の飽和を実像と整数格子の共通部分で表す。整数像そのものを使うと
ねじれに由来する指数が残る。定理16.16 の調和空間を射影先に保ち、
整数核の実線形包の中で補題C.6 を使う。
-/

open Module Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice
open SHIGURE.Diagnostic

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- 定理C.7 の飽和微分像の実線形包。始域の全格子 `N` が実空間を張り、
整数微分の像が終域の格子 `L` に入ることを使う。 -/
theorem span_sat (a : E →ₗ[ℝ] F) (N : Submodule ℤ E) [DiscreteTopology N] [IsZLattice ℝ N]
    (L : Submodule ℤ F) (ha : N.map (a.restrictScalars ℤ) ≤ L) :
    span ℝ (↑(L ⊓ (LinearMap.range a).restrictScalars ℤ) : Set F) = LinearMap.range a := by
  refine le_antisymm (span_le.mpr fun _ hx => hx.2) ?_
  have him : span ℝ (a '' (N : Set E)) = LinearMap.range a := by
    rw [← map_span, IsZLattice.span_top, Submodule.map_top]
  refine him.ge.trans (span_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨ha ⟨x, hx, rfl⟩, x, rfl⟩

variable [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

/-- 定理C.7 で補題C.6 を適用する直交和。本文の複体条件により微分像は
次の微分の核に入り、定理16.16 の調和空間はその核の中での直交補になる。 -/
private theorem ker_eq_range_sup_harmonic (a : E →ₗ[ℝ] F) (b : F →ₗ[ℝ] G)
    (h : b.comp a = 0) :
    LinearMap.ker b = LinearMap.range a ⊔ Hodge.harmonic a b := by
  have hh : Hodge.harmonic a b = (LinearMap.range a)ᗮ ⊓ LinearMap.ker b := by
    refine le_antisymm (le_inf (Hodge.decomposition_isOrtho a b h).1.ge
      (fun x hx => ((Hodge.harmonic_iff a b x).mp hx).1)) ?_
    intro x hx
    refine (Hodge.harmonic_iff a b x).mpr ⟨hx.2, (inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
    rw [LinearMap.adjoint_inner_right]
    exact (mem_orthogonal _ _).mp hx.1 _ ⟨a.adjoint x, rfl⟩
  rw [hh, sup_orthogonal_inf_of_hasOrthogonalProjection (LinearMap.range_le_ker_iff.mpr h)]

/-- 定理C.7 の調和格子の全格子性と `vol(Zⁿ) = bₙ Rₙ`。
本文の連続する整数微分の実係数化を `a`, `b` とし、複体条件と整数格子を使う。
`b` の整数像の離散性は次の次数の整数格子への包含から `discrete_of_le` で得られる。 -/
theorem volume_harmonic (a : E →ₗ[ℝ] F) (b : F →ₗ[ℝ] G) (h : b.comp a = 0)
    (N : Submodule ℤ E) [DiscreteTopology N] [IsZLattice ℝ N]
    (L : Submodule ℤ F) [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology (L.map (b.restrictScalars ℤ))] (ha : N.map (a.restrictScalars ℤ) ≤ L) :
    let B := L ⊓ (LinearMap.range a).restrictScalars ℤ
    let Z := L ⊓ (LinearMap.ker b).restrictScalars ℤ
    let P := Z.map ((Hodge.harmonic a b).orthogonalProjection.toLinearMap.restrictScalars ℤ)
    letI : DiscreteTopology B := discrete_of_le (show B ≤ L from inf_le_left)
    letI : DiscreteTopology Z := discrete_of_le (show Z ≤ L from inf_le_left)
    ∃ _ : DiscreteTopology P, IsZLattice ℝ P ∧ volume Z = volume B * volume P := by
  intro B Z P
  letI : DiscreteTopology B := discrete_of_le (show B ≤ L from inf_le_left)
  letI : DiscreteTopology Z := discrete_of_le (show Z ≤ L from inf_le_left)
  have hz : Z ≤ L := inf_le_left
  have hk : LinearMap.range a ≤ LinearMap.ker b := LinearMap.range_le_ker_iff.mpr h
  have hb : B ≤ Z := fun _ hx => ⟨hx.1, hk hx.2⟩
  exact volume_product_of_span_sup _ _ hb (saturated_inter hz (LinearMap.range a))
    (span_sat a N L ha) ((span_kernel b L).trans (ker_eq_range_sup_harmonic a b h))
    (Hodge.decomposition_isOrtho a b h).1.ge

end SHIGURE.IntegerRegulator.Lattice
