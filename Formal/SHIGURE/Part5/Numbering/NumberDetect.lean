import Formal.SHIGURE.Part5.Numbering.NumberComponents
import Formal.SHIGURE.Part5.Numbering.NumberLift

/-!
# 命題D.9・定理16.32　固定した幾何ファイバーでの開閉集合の検出

## Implementation notes

非空な開閉集合の像が基底全体なら、指定した幾何基点の上に点が取れる。
差集合にも適用して、二つの開閉集合の包含判定およびグラフの被覆判定に使う。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ U) (q : R ⟶ U) [IsFinite q] [Etale q] [ConnectedSpace U]

/-- 命題D.9 の連結基底上の非空な開閉部分は、任意の固定した幾何基点の上に点を持つ。 -/
theorem exists_mem_clopen {D : Set R} (h : IsClopen D) (n : D.Nonempty) :
    ∃ y : Fiber x q, y.val (IsLocalRing.closedPoint Ω) ∈ D := by
  have e : x (IsLocalRing.closedPoint Ω) ∈ q '' D := by
    rw [image_nonempty_clopen q h n]
    trivial
  obtain ⟨z, hz, he⟩ := e
  obtain ⟨y, hy⟩ := lift_point x q z he
  exact ⟨y, hy.symm ▸ hz⟩

/-- 命題D.9 の二つの開閉部分の包含は幾何基点上の点だけで判定できる。 -/
theorem clopen_subset {D E : Set R} (h : IsClopen D) (k : IsClopen E)
    (e : ∀ y : Fiber x q, y.val (IsLocalRing.closedPoint Ω) ∈ D →
      y.val (IsLocalRing.closedPoint Ω) ∈ E) : D ⊆ E := by
  intro z hz
  by_contra he
  obtain ⟨y, hy⟩ := exists_mem_clopen x q (h.diff k) ⟨z, hz, he⟩
  exact hy.2 (e y hy.1)

/-- 命題D.9 の開閉部分が全体になることの幾何基点での判定。 -/
theorem clopen_univ {D : Set R} (h : IsClopen D)
    (e : ∀ y : Fiber x q, y.val (IsLocalRing.closedPoint Ω) ∈ D) : D = Set.univ :=
  Set.univ_subset_iff.mp (clopen_subset x q isClopen_univ h fun y _ => e y)

end SHIGURE.Diagnostic.Numbering
