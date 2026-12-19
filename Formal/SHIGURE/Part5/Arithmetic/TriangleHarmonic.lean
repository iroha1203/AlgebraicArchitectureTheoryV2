import Formal.SHIGURE.Part5.Arithmetic.TriangleZero
import Formal.SHIGURE.Part5.Arithmetic.TriangleTorsion

/-!
# 例C.8　三角形の実調和空間の対角元

## Implementation notes

周期和を実直交性に結ぶため、標準基底の内積計算を全ての整数辺に対して行う。直交性を実線形包へ拡大すると実像全体が対角元に直交する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Two
open Matrix Submodule
open scoped InnerProductSpace

/-- 例C.8 の三角形の辺を標準内積の座標へ埋め込む。 -/
abbrev edgeEmbed : (Fin 3 → ℤ) →ₗ[ℤ] (metric triangle).Space 1 :=
  embed (complex triangle) 1 ((metric triangle).coord 1)

/-- 例C.8 の三角形の対角元との内積は閉路の周期。 -/
theorem inner_diagonal (z : Fin 3 → ℤ) :
    ⟪edgeEmbed z, edgeEmbed (fun _ => 1)⟫_ℝ = ((z 0 + z 1 + z 2 : ℤ) : ℝ) := by
  let e := Pi.basisFun ℤ (Fin 3)
  have h : Orthonormal ℝ (fun i => edgeEmbed (e i)) := orthonormal triangle 1
  have eq (v : Fin 3 → ℤ) : edgeEmbed v = ∑ i, (v i : ℝ) • edgeEmbed (e i) := by
    simp only [Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_sum]
    apply congrArg edgeEmbed
    funext j
    simp [e, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  rw [eq z, eq (fun _ => 1)]
  simpa [Fin.sum_univ_succ, add_assoc] using
    h.inner_sum (fun i => (z i : ℝ)) (fun _ => (1 : ℝ)) Finset.univ

/-- 例C.8 の次数1の調和空間。 -/
abbrev edgeHarmonic :=
  Hodge.harmonic ((metric triangle).d (1-1) 1) ((metric triangle).d 1 (1+1))

/-- 例C.8 の実対角元は調和的。次項の零性と頂点差の総和が零であることによる。 -/
theorem diagonal_mem : edgeEmbed (fun _ => 1) ∈ edgeHarmonic := by
  let G := metric triangle
  haveI := outside triangle (1+1) (by decide)
  haveI := G.space_subsingleton (1+1)
  rw [edgeHarmonic, Hodge.harmonic_eq_orthogonal, show G.d 1 (1+1) = 0 from Subsingleton.elim _ _,
    map_zero, LinearMap.range_zero, sup_bot_eq]
  have hs : span ℝ (↑(G.image 1) : Set (G.Space 1)) = LinearMap.range (G.d (1-1) 1) := by
    change span ℝ ((G.d (1-1) 1) '' (G.lattice (1-1) : Set (G.Space (1-1)))) = _
    rw [← map_span, IsZLattice.span_top, Submodule.map_top]
  rw [← hs, Submodule.mem_orthogonal]
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := hx
    change ⟪realD (complex triangle) 0 1 (G.coord 0) (G.coord 1) (embed _ 0 (G.coord 0) v), edgeEmbed (fun _ => 1)⟫_ℝ = 0
    rw [real_d_embed, Three.d_zero]
    exact (inner_diagonal (triangle *ᵥ v)).trans (by rw [triangle_period, Int.cast_zero])
  | zero => exact inner_zero_left _
  | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
  | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]

end Two

end SHIGURE.IntegerRegulator
