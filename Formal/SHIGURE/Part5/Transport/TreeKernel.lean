import Formal.SHIGURE.Part5.Transport.TreeIdeal

/-!
# 構成14.6b　構造保存射の核と商加群

## Implementation notes

構造保存から核が操作イデアルになることを示す。評価写像を商へ降ろすとき、
関係元における消滅の検査だけで済むようにする。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R : Type u} [CommRing R] {σ : Signature.{u}} {A B : TensorStructure R σ}

/-- 核は全ての操作で閉じる。 -/
theorem closed_kernel (h : A ⟶ B) :
    Closed A (fun s => LinearMap.ker (h.onSort s)) where
  total f x i e := by
    rw [LinearMap.mem_ker,h.preservesTotal]
    exact (B.total f).map_coord_zero i (LinearMap.mem_ker.mp e)
  quantity q x i e := by
    rw [LinearMap.mem_ker,h.preservesQuantity]
    exact (B.quantity q).map_coord_zero i (LinearMap.mem_ker.mp e)

/-- 関係元を零に送る構造保存射を各商加群で評価する。 -/
def descend (h : A ⟶ B) {D : ∀ s, Set (A.carrier s)}
    (z : ∀ i, D i ⊆ LinearMap.ker (h.onSort i)) (s) :
    (A.carrier s ⧸ generated A D s) →ₗ[R] B.carrier s :=
  (generated A D s).liftQ (h.onSort s) (least A D (closed_kernel h) z s)

/-- 商に送ってから降ろした写像で読むと元の値を得る。 -/
theorem descend_apply (h : A ⟶ B) {D : ∀ s, Set (A.carrier s)}
    (z : ∀ i, D i ⊆ LinearMap.ker (h.onSort i)) (s) (x : A.carrier s) :
    descend h z s ((generated A D s).mkQ x) = h.onSort s x := rfl

end SHIGURE.Transport.Multilinear
