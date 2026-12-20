import Formal.SHIGURE.Part5.Geometry.BettiMinor
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.Topology.Semicontinuity.Basic

/-!
# 補題D.4　小行列式の基本開集合と一次 Betti 数の上半連続性

## Implementation notes

局所代表を取った開近傍をスキーム `X` として扱い、小行列式をその大域切断とする。
アフィン座標を選ぶ必要はなく、各点での剰余体への評価が非零となる基本開集合を使う。
正の閾値 `r` に対して小行列式の次数を自然数で `n₁ + 1 - r` と書くと、
`r ≤ n₁` では本文の次数に一致し、`n₁ < r` では階数の下限が自動的に零となる。
-/

namespace SHIGURE.Diagnostic.Betti

open AlgebraicGeometry

variable {I J L : Type*} [Fintype I] [Fintype J]

/-- 補題D.4 の `le_rank_iff` を切断の行列に適用する補題。有限な行と列は
局所代表の有限階数自由性に由来する。各点で非零の小行列式が同じ階数下限を近傍で保証する。 -/
theorem isOpen_le_rank (X : Scheme) (M : Matrix J I Γ(X, ⊤)) (t : ℕ) :
    IsOpen {x : X | t ≤ (M.map (X.Γevaluation x).hom).rank} := by
  refine isOpen_iff_forall_mem_open.mpr fun x hx => ?_
  obtain ⟨r, c, h⟩ := (le_rank_iff (M.map (X.Γevaluation x).hom) t).mp hx
  have hmem (y : X) : y ∈ X.basicOpen (minor M r c) ↔
      minor (M.map (X.Γevaluation y).hom) r c ≠ 0 := by
    rw [← map_minor]
    exact (X.evaluation_ne_zero_iff_mem_basicOpen y (U := ⊤) trivial _).symm
  refine ⟨_, ?_, (X.basicOpen (minor M r c)).isOpen, (hmem x).mpr h⟩
  intro y hy
  exact (le_rank_iff (M.map (X.Γevaluation y).hom) t).mpr ⟨r, c, (hmem y).mp hy⟩

/-- 補題D.4 の局所的な上半連続性。スキーム `X` は三項が自由となる近傍、
有限添字は各項の基底、`A` と `B` はその基底での二つの微分に対応する。
`value` と一次コホモロジー次元の同定に使う合成零は、開条件の証明には不要。 -/
theorem upperSemicontinuous_value [Fintype L] (X : Scheme)
    (A : Matrix J I Γ(X, ⊤)) (B : Matrix L J Γ(X, ⊤)) :
    UpperSemicontinuous (fun x : X => value A B (X.evaluation ⊤ x (by simp)).hom) := by
  rw [upperSemicontinuous_iff_isOpen_preimage]
  intro r
  by_cases hr : r = 0
  · simp [hr]
  convert isOpen_le_rank X (block A B) (Fintype.card J + 1 - r) using 1
  ext x
  change Fintype.card J - ((block A B).map (X.Γevaluation x).hom).rank < r ↔ _
  rw [Set.mem_setOf_eq]
  omega

end SHIGURE.Diagnostic.Betti
