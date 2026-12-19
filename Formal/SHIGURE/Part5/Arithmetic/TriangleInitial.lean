import Formal.SHIGURE.Part5.Arithmetic.TriangleZero

/-!
# 例C.8　三角形の零次射影格子

## Implementation notes

調和格子を周囲の空間に戻して閉元格子と比較する。体積の一致だけでは部分格子の一致が得られないため、直前の項が零の場合の射影を元ごとに計算する。
-/

open CategoryTheory Module
universe u v w
noncomputable section
namespace SHIGURE.IntegerRegulator
open SHIGURE.Diagnostic Lattice
namespace Two
open Matrix Submodule
open scoped InnerProductSpace

/-- 例C.8 で必要な初項の調和格子。本文の二項複体では直前の項は零である。 -/
theorem projected_of_prev {C : CochainComplex (ModuleCat.{u} ℤ) ℤ}
    (G : Metric C) (n : ℤ) [Subsingleton (C.X (n-1))] :
    (G.projected n).map
      ((Hodge.harmonic (G.d (n-1) n) (G.d n (n+1))).subtype.restrictScalars ℤ) =
      G.cycles n := by
  haveI := G.space_subsingleton (n-1)
  let H := Hodge.harmonic (G.d (n-1) n) (G.d n (n+1))
  have he (x : G.Space n) (hx : x ∈ G.cycles n) :
      (H.orthogonalProjection x).val = x := by
    have h : x ∈ H := (Hodge.harmonic_iff _ _ _).mpr ⟨hx.2, Subsingleton.elim _ _⟩
    exact congrArg Subtype.val
      (Submodule.orthogonalProjection_mem_subspace_eq_self (⟨x,h⟩ : H))
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    change (H.orthogonalProjection x).val ∈ G.cycles n
    rwa [he x hx]
  · intro x hx
    exact ⟨_, ⟨x, hx, rfl⟩, he x hx⟩

/-- 例C.8 の整数 H⁰ の調和格子は三角形の定数整数ベクトル全体。 -/
theorem projected_zero_triangle :
    ((metric triangle).projected 0).map
      ((Hodge.harmonic ((metric triangle).d (0-1) 0)
        ((metric triangle).d 0 (0+1))).subtype.restrictScalars ℤ) =
    Submodule.span ℤ
      {embed (complex triangle) 0 ((metric triangle).coord 0) (fun _ => (1 : ℤ))} := by
  haveI := outside triangle (0-1) (by decide)
  exact (projected_of_prev (metric triangle) 0).trans cycles_zero_triangle

end Two

end SHIGURE.IntegerRegulator
