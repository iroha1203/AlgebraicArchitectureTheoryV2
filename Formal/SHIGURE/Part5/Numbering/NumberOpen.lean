import Formal.SHIGURE.Part5.Numbering.NumberPower
import Formal.SHIGURE.Part5.Numbering.NumberEqual

/-!
# 命題D.9・定理16.32　相異なる根を並べる開閉部分

## Implementation notes

相対直積の二座標の一致はスキームの対角で判定する。全ての相異なる添字対に対し
その補集合を交叉し、零個の根の場合も同じ構成に含める。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Numbering

variable {U R T : Scheme.{u}} (q : R ⟶ U) (n : ℕ)

/-- 命題D.9 の相対直積の二つの座標が一致する部分。 -/
def collision (i j : Fin n) : Set (power q n) :=
  eqLocus q (coordinate q n i) (coordinate q n j)
    ((coordinate_projection q n i).trans (coordinate_projection q n j).symm)

/-- 命題D.9 の異なる添字に同じ根が現れない部分。 -/
def distinct : Set (power q n) :=
  ⋂ p : {p : Fin n × Fin n // p.1 ≠ p.2}, (collision q n p.val.1 p.val.2)ᶜ

/-- 命題D.9 の相異なる根を取る条件は、番号の組ごとの衝突を避けること。 -/
theorem mem_distinct {z : power q n} :
    z ∈ distinct q n ↔ ∀ i j, z ∈ collision q n i j → i = j := by
  rw [distinct, Set.mem_iInter]
  exact ⟨fun h i j e => by_contra fun ne => h ⟨(i, j), ne⟩ e, fun h p e => p.2 (h _ _ e)⟩

/-- 命題D.9 の幾何点での相異性は座標の射の単射性を意味する。 -/
theorem point_mem_distinct [Etale q] {Ω : Type u} [Field Ω]
    (z : Spec (.of Ω) ⟶ power q n) :
    z (IsLocalRing.closedPoint Ω) ∈ distinct q n ↔
      Function.Injective (fun i => z ≫ coordinate q n i) := by
  simp only [mem_distinct, collision, point_mem_eqLocus_iff]
  exact ⟨fun e _ _ => e _ _, fun e _ _ h => e h⟩

variable [IsFinite q] [Etale q]

/-- 命題D.9 で有限 étale 性により一致集合は開かつ閉、従って相異性も開かつ閉。 -/
theorem isClopen_distinct : IsClopen (distinct q n) :=
  isClopen_iInter_of_finite fun _ => (isClopen_eqLocus _ _ _ _).compl

/-- 命題D.9 の番号付けに使う開部分。 -/
def locus : (power q n).Opens := ⟨distinct q n, (isClopen_distinct q n).isOpen⟩

/-- 命題D.9 の番号付けの開部分の像は相異性の条件を満たす点の全体。 -/
theorem range_locus : Set.range (locus q n).ι = distinct q n := by simp [locus]

/-- 命題D.9 で使う相異なる座標の開部分は閉部分でもある。 -/
instance closed_locus : IsClosedImmersion (locus q n).ι :=
  .of_isPreimmersion _ (by rw [range_locus]; exact (isClopen_distinct q n).isClosed)

/-- 命題D.9 の相異なる n 個の根のスキーム。 -/
abbrev tuples := (locus q n).toScheme

/-- 命題D.9 の相異なる n 個の根を忘れる射。 -/
abbrev forget : tuples q n ⟶ U := (locus q n).ι ≫ projection q n

/-- 命題D.9 の i 番目の根。 -/
abbrev entry (i : Fin n) : tuples q n ⟶ R := (locus q n).ι ≫ coordinate q n i

/-- 命題D.9 の各根は同じ基底の上にある。 -/
theorem entry_comp (i : Fin n) : entry q n i ≫ q = forget q n := by
  rw [entry, Category.assoc, coordinate_projection]

end SHIGURE.Diagnostic.Numbering
