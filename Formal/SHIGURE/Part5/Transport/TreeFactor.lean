import Formal.SHIGURE.Part5.Transport.TreeKernel
import Formal.SHIGURE.Part5.Transport.TreeQuotient

/-!
# 構成14.6b　商を通る構造保存射

## Implementation notes

各入力の持ち上げは存在だけを使う。商での操作保存を全射性で元の構造に戻し、
関係元を消す射を一意に降ろす。入力のない操作については空の入力列を持ち上げる。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {A B : TensorStructure R σ}
    {D : ∀ s, Set (A.carrier s)} (h : A ⟶ B) (z : ∀ s, D s ⊆ LinearMap.ker (h.onSort s))

/-- 構成14.6b の関係元が零に移るときに得る商上の射。 -/
def factor : quotient (closed_generated A D) ⟶ B where
  onSort := descend h z
  preservesTotal f x := by
    choose y hy using fun j => project_surjective (closed_generated A D) j.1 (x j)
    rw [← funext hy, ← (project (closed_generated A D)).preservesTotal]
    exact h.preservesTotal f y
  preservesQuantity q x := by
    choose y hy using fun j => project_surjective (closed_generated A D) j.1 (x j)
    rw [← funext hy, ← (project (closed_generated A D)).preservesQuantity]
    exact h.preservesQuantity q y

/-- 商射との合成はもとの射を返す。 -/
theorem project_factor : project (closed_generated A D) ≫ factor h z = h := by
  apply TensorStructure.Hom.ext
  rfl

/-- 各 sort の商射の全射性により商からの射は一意に決まる。 -/
theorem project_ext {J : Family A} (c : Closed A J) {g g' : quotient c ⟶ B}
    (e : project c ≫ g = project c ≫ g') : g = g' := by
  apply TensorStructure.Hom.ext
  funext s
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := project_surjective c s x
  exact congrArg (fun f : A ⟶ B => f.onSort s y) e

end SHIGURE.Transport.Multilinear
