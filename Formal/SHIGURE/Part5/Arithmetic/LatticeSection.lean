import Formal.SHIGURE.Part5.Arithmetic.LatticePositive
import Formal.SHIGURE.Part5.Arithmetic.LatticeGram
import Formal.SHIGURE.Part5.Arithmetic.LatticeExtend
import Formal.SHIGURE.Part5.Arithmetic.LatticeFull

/-!
# 定理C.7　部分空間内の格子の直交射影と体積

## Implementation notes

定理C.7 のコサイクル格子は一般にコチェイン空間全体を張らない。
実線形包に周囲空間を取り替えると調和空間とその射影の型まで変わるため、
周囲空間内の直交和 `W ⊔ H` 上で `H` と `Wᗮ` への射影を比較する。
補題C.6 の整数基底延長と Gram 行列式の計算をこの直交和に適用する。
-/

open Module Matrix Submodule
open scoped InnerProductSpace
noncomputable section
namespace SHIGURE.IntegerRegulator.Lattice

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {M L : Submodule ℤ E} [DiscreteTopology L] [DiscreteTopology M]

/-- 定理C.7 で補題C.6 を実線形包に適用するための射影の比較。
本文の直交分解の両成分を `W`, `H` とし、その和に属するベクトルを扱う。 -/
private theorem section_projection {W H : Submodule ℝ E} (ho : H ≤ Wᗮ)
    {x : E} (hx : x ∈ W ⊔ H) : H.starProjection x = Wᗮ.starProjection x := by
  obtain ⟨w, hw, y, hy, rfl⟩ := mem_sup.mp hx
  rw [eq_starProjection_of_mem_orthogonal' hy (IsOrtho.symm ho hw) (add_comm w y),
    eq_starProjection_of_mem_orthogonal' (ho hy) (W.le_orthogonal_orthogonal hw) (add_comm w y)]

/-- 定理C.7 の調和格子の体積計算。補題C.6 の射影基底の独立性、
整数生成性、実線形包の表示から離散性と体積を同時に得る。 -/
private theorem volume_of_generators (P : Submodule ℤ E) (v : J → E)
    (hi : LinearIndependent ℝ v) (hp : P = span ℤ (Set.range v))
    (ht : span ℝ (P : Set E) = ⊤) :
    ∃ _ : DiscreteTopology P, IsZLattice ℝ P ∧ volume P = content v := by
  rw [hp, span_span_of_tower] at ht
  let b := Basis.mk hi ht.ge
  have hb : (⇑b) = v := Basis.coe_mk _ _
  rw [← hb] at hp
  subst P
  refine ⟨inferInstance, inferInstance, ?_⟩
  rw [volume_eq_content _ (b.restrictScalars ℤ)]
  simp only [Basis.restrictScalars_apply, hb]

omit [DiscreteTopology L] [Fintype I] [Fintype J] [DecidableEq J] in
/-- 定理C.7 の整数基底延長で前半が `W` を張り、`H` と直交するため、
後半の射影が格子の射影像を整数係数で生成する。 -/
private theorem section_span (W H : Submodule ℝ E) (c : Basis (I ⊕ J) ℤ L)
    (hu : span ℝ (Set.range fun i => (c (.inl i) : E)) = W) (ho : H ≤ Wᗮ) :
    L.map (H.orthogonalProjection.toLinearMap.restrictScalars ℤ) =
      span ℤ (Set.range fun j => H.orthogonalProjection (c (.inr j))) := by
  let p := H.orthogonalProjection.toLinearMap.restrictScalars ℤ
  have hc : span ℤ (Set.range (L.subtype ∘ c)) = L := by
    rw [Set.range_comp, ← map_span, c.span_eq, Submodule.map_top, range_subtype]
  calc
    L.map p = (span ℤ (Set.range (L.subtype ∘ c))).map p :=
      congrArg (Submodule.map p) hc.symm
    _ = span ℤ (Set.range (p ∘ L.subtype ∘ c)) := by rw [map_span, Set.range_comp p]
    _ = _ := by
      refine le_antisymm (span_le.mpr ?_) (span_mono ?_)
      · rintro _ ⟨i | j, rfl⟩
        · have hi : (c (.inl i) : E) ∈ W := hu ▸ subset_span (Set.mem_range_self i)
          have hz : (p ∘ L.subtype ∘ c) (.inl i) = 0 :=
            orthogonalProjection_eq_zero_iff.mpr (IsOrtho.symm ho hi)
          rw [hz]
          exact zero_mem _
        · exact subset_span ⟨j, rfl⟩
      · rintro _ ⟨j, rfl⟩
        exact ⟨.inr j, rfl⟩

omit [DecidableEq J] in
/-- 定理C.7 で調和格子を測る基底の独立性。本文の離散性から延長基底は
実独立であり、先頭の実線形包 `W` は直交射影の核になる。 -/
private theorem section_independent (W H : Submodule ℝ E) (c : Basis (I ⊕ J) ℤ L)
    (hu : span ℝ (Set.range fun i => (c (.inl i) : E)) = W)
    (he : span ℝ (L : Set E) = W ⊔ H) (ho : H ≤ Wᗮ) :
    LinearIndependent ℝ (fun j => H.orthogonalProjection (c (.inr j))) := by
  have hd := (linearIndependent_sum.mp (linearIndependent_basis L c)).2
  apply LinearIndependent.of_comp H.subtype
  have eq : H.subtype ∘ (fun j => H.orthogonalProjection (c (.inr j))) =
      Wᗮ.starProjection.toLinearMap ∘ (fun j => (c (.inr j) : E)) := by
    funext j
    exact section_projection ho (he ▸ subset_span (c (.inr j)).property)
  rw [eq]
  apply hd.1.map (f := Wᗮ.starProjection.toLinearMap)
  rw [ker_starProjection, orthogonal_orthogonal, ← hu]
  exact hd.2.symm

/-- 定理C.7 の `vol(Zⁿ) = bₙ Rₙ` に用いる補題C.6 の部分空間版。
`L` 内の飽和部分格子 `M` とその実線形包 `W`、および `L` の実線形包内の
直交補 `H` を取り、射影像の全格子性と体積の積公式を示す。 -/
theorem volume_product_of_span_sup (W H : Submodule ℝ E) (h : M ≤ L)
    (hs : Saturated (M.comap L.subtype)) (hw : span ℝ (M : Set E) = W)
    (he : span ℝ (L : Set E) = W ⊔ H) (ho : H ≤ Wᗮ) :
    let P := L.map (H.orthogonalProjection.toLinearMap.restrictScalars ℤ)
    ∃ _ : DiscreteTopology P, IsZLattice ℝ P ∧ volume L = volume M * volume P := by
  obtain ⟨c, hc⟩ := exists_basis_extension_of_saturated _ hs
    ((finBasis ℤ M).map (comapSubtypeEquivOfLe h).symm)
  let u := fun i => (c (.inl i) : E)
  let v := fun j => (c (.inr j) : E)
  have eu : u = fun i => (finBasis ℤ M i : E) := by
    funext i
    dsimp only [u]
    rw [hc, Basis.map_apply]
    rfl
  have hu : span ℝ (Set.range u) = W := by rw [eu, span_basis, hw]
  let P := L.map (H.orthogonalProjection.toLinearMap.restrictScalars ℤ)
  have ht : span ℝ (P : Set H) = ⊤ := by
    change span ℝ (H.orthogonalProjection.toLinearMap '' (L : Set E)) = ⊤
    rw [← map_span, he, eq_top_iff]
    intro y _
    exact ⟨y, (show H ≤ W ⊔ H from le_sup_right) y.property, orthogonalProjection_mem_subspace_eq_self y⟩
  obtain ⟨hd, hl, hv⟩ := volume_of_generators P _ (section_independent W H c hu he ho)
    (section_span W H c hu ho) ht
  refine ⟨hd, hl, ?_⟩
  have ec : (fun i => (c i : E)) = Sum.elim u v := by funext i; cases i <;> rfl
  have eg : gram ℝ (fun j => H.orthogonalProjection (v j)) =
      gram ℝ (fun j => Wᗮ.orthogonalProjection (v j)) := by
    have eq (j) : H.starProjection (v j) = Wᗮ.starProjection (v j) :=
      section_projection ho (he ▸ subset_span (c (.inr j)).property)
    ext i j
    change ⟪H.starProjection (v i), H.starProjection (v j)⟫_ℝ =
      ⟪Wᗮ.starProjection (v i), Wᗮ.starProjection (v j)⟫_ℝ
    rw [eq, eq]
  change volume L = volume M * volume P
  rw [volume_eq_content L c, ec, content_sum_elim W u v hu, hv,
    show content u = volume M by rw [eu, volume_eq], content_eq, content_eq, eg]

end SHIGURE.IntegerRegulator.Lattice
