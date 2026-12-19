import Formal.SHIGURE.Part5.Arithmetic.LatticeImage
import Formal.SHIGURE.Part5.Arithmetic.LatticeExtend
import Formal.SHIGURE.Part5.Arithmetic.LatticeMeasure

/-!
# 補題C.6　全格子の直交射影

## Implementation notes

部分格子を同じ内積空間の整数部分加群として保ち、包含のもとで飽和性を評価するために comap を使う。射影像を実基底の整数線形包と同定することで離散性と実生成性の両方を得る。
-/

open Module Matrix Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]

omit [IsZLattice ℝ L] [DiscreteTopology L] [DiscreteTopology M] [FiniteDimensional ℝ E] in
/-- 補題C.6 で部分格子の実線形包をその整数基底で計算する。 -/
theorem span_basis {I : Type*} (b : Basis I ℤ M) :
    span ℝ (Set.range fun i => (b i : E)) = span ℝ (M : Set E) := by
  have h : span ℤ (Set.range fun i => (b i : E)) = M := by
    change span ℤ (Set.range (M.subtype ∘ b)) = M
    rw [Set.range_comp, ← map_span, b.span_eq, Submodule.map_top, range_subtype]
  rw [← span_span_of_tower ℤ ℝ, h]

/-- 補題C.6 の延長基底。包含と飽和性から前半が M の実線形包を張る整数基底を得る。 -/
theorem extension_span (h : M ≤ L) (hs : Saturated (M.comap L.subtype)) :
    ∃ c : Basis (Fin (finrank ℤ M) ⊕ Fin (finrank ℤ (L ⧸ M.comap L.subtype))) ℤ L,
    (∀ i, (c (.inl i) : E) = (finBasis ℤ M i : E)) ∧
    span ℝ (Set.range (fun i => c.ofZLatticeBasis ℝ L (.inl i))) = span ℝ (M : Set E) := by
  obtain ⟨c, hc⟩ := exists_basis_extension_of_saturated _ hs
    ((finBasis ℤ M).map (comapSubtypeEquivOfLe h).symm)
  have e (i) : (c (.inl i) : E) = (finBasis ℤ M i : E) := by
    rw [hc, Basis.map_apply]
    rfl
  refine ⟨c, e, ?_⟩
  simp_rw [Basis.ofZLatticeBasis_apply, e]
  exact span_basis _

/-- 補題C.6。全格子を飽和部分格子の実線形包の直交補へ射影した像は全格子。 -/
theorem projected_full (h : M ≤ L) (hs : Saturated (M.comap L.subtype)) :
    let W := span ℝ (M : Set E)
    let P := L.map (Wᗮ.orthogonalProjection.toLinearMap.restrictScalars ℤ)
    ∃ _ : DiscreteTopology P, IsZLattice ℝ P := by
  obtain ⟨c, _, hc⟩ := extension_span h hs
  dsimp only
  rw [projected_eq_span L _ c hc]
  exact ⟨inferInstance, inferInstance⟩

end SHIGURE.IntegerRegulator.Lattice
