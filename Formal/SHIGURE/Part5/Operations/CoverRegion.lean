import Formal.SHIGURE.Part5.Operations.Cover

/-!
# 構成16.12 の被覆の交差図式

## Implementation notes

定理12.5 で制限写像を合成するため、交差を表す添字列の長さで場合分けすると、
同じ領域の異なる表示を比較する必要が生じる。そこで `Cech.Region` の台集合を
分類する。非空な領域では頂点を含む被覆元が極大で、辺一点の交差が極小となる。
-/

open SHIGURE.Cech
universe z
namespace SHIGURE.Diagnostic.Operation
variable (K : Cells.{z})

/-- 構成16.12 の `star` の API 補題。定理12.5 の交差図式で頂点を含む領域は、
その頂点の被覆元に限る。各被覆元の頂点は一つなので、単純性は不要。 -/
theorem star_region_eq_of_vertex_mem {A : Region (star K)} {x : K.V}
    (hx : Sum.inl x ∈ A.val) : A.val = star K x := by
  obtain ⟨S, ⟨i, hi⟩, hS⟩ := A.property
  rw [hS] at hx ⊢
  have heq (j) (hj : j ∈ S) : x = j :=
    (vertex_mem K x j).mp (Set.mem_iInter₂.mp hx j hj)
  refine Set.Subset.antisymm (fun a ha => ?_) (fun a ha => Set.mem_iInter₂.mpr ?_)
  · rw [heq i hi]
    exact Set.mem_iInter₂.mp ha i hi
  · intro j hj
    rw [← heq j hj]
    exact ha

/-- 構成16.12 の `star` の API 補題。定理12.5 の交差図式の任意の領域を分類する。
§16.5 の単純性により、異なる二頂点に共通する辺は高々一本である。 -/
theorem star_region_cases (h : Simple K) (A : Region (star K)) :
    A.val = ∅ ∨ (∃ x, A.val = star K x) ∨ ∃ e, A.val = {Sum.inr e} := by
  rcases Set.eq_empty_or_nonempty A.val with h0 | hA
  · exact .inl h0
  obtain ⟨S, ⟨x, hx⟩, hS⟩ := A.property
  by_cases hxy : ∃ y ∈ S, x ≠ y
  · obtain ⟨y, hy, hne⟩ := hxy
    have common {a} (ha : a ∈ A.val) :=
      star_common K hne (Set.mem_iInter₂.mp (hS ▸ ha) x hx)
        (Set.mem_iInter₂.mp (hS ▸ ha) y hy)
    obtain ⟨a, ha⟩ := hA
    obtain ⟨e, rfl, he⟩ := common ha
    refine .inr (.inr ⟨e, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ha)⟩)
    intro b hb
    obtain ⟨f, rfl, hf⟩ := common hb
    exact congrArg Sum.inr (h.unique (hf.trans he.symm))
  · refine .inr (.inl ⟨x, star_region_eq_of_vertex_mem K ?_⟩)
    rw [hS]
    exact Set.mem_iInter₂.mpr fun y hy =>
      (vertex_mem K x y).mpr (Classical.byContradiction fun hne => hxy ⟨y, hy, hne⟩)

/-- 構成16.12 のアフィン遷移を定理12.5 の制限写像に用いるための API 補題。
§16.5 の単純性の下で、非空交差への二段の制限は少なくとも一方が恒等となる。 -/
theorem star_region_eq_or_eq (h : Simple K) {A B C : Region (star K)}
    (hAB : A ≤ B) (hBC : B ≤ C) (hA : A.val.Nonempty) : A = B ∨ B = C := by
  change A.val ⊆ B.val at hAB
  change B.val ⊆ C.val at hBC
  rcases star_region_cases K h B with h0 | ⟨x, hx⟩ | ⟨e, he⟩
  · exact ((hA.mono hAB).ne_empty h0).elim
  · have hv : Sum.inl x ∈ B.val := by rw [hx]; exact (vertex_mem K x x).mpr rfl
    exact .inr (Subtype.ext (hx.trans (star_region_eq_of_vertex_mem K (hBC hv)).symm))
  · rw [he] at hAB
    exact .inl (Subtype.ext ((hA.subset_singleton_iff.mp hAB).trans he.symm))

end SHIGURE.Diagnostic.Operation
