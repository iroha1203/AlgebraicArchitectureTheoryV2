import Formal.SHIGURE.Part5.Transport.TreeKernel

/-!
# 構成14.6b　自由加群の単項操作と関係元の検査

## Implementation notes

異なる二つの sort を結ぶ単項操作を使う。入力側の葉を零にするときは
出力側で接ぎ合わせた木も零にする必要がある。両方を残すときの商評価と比較する。
-/

open CategoryTheory
noncomputable section
namespace SHIGURE.Transport.Multilinear.Test

/-- 入力 true から出力 false に向かう操作。 -/
def signature : Signature where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[true],false⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- 各 sort に一つずつ葉を置く整数上の自由構造。 -/
abbrev trees := Tree.free ℤ signature (fun _ => Unit)

/-- 単項操作に渡す葉。 -/
def leaf (i : TensorPosition (signature.totalArity ()).inputs) :
    Tree signature (fun _ => Unit) i.1 := .leaf ()

/-- 操作を適用した木は基底ベクトルであり、消えていない。 -/
theorem node_ne :
    trees.total () (fun i => Tree.basis ℤ signature (fun _ => Unit) i.1 (leaf i)) ≠ 0 := by
  intro z
  have e := Tree.graft_basis ℤ (a := signature.totalArity ())
    (Tree.total (σ := signature) ()) leaf
  exact (Tree.basis ℤ signature (fun _ => Unit) (signature.totalArity ()).output).ne_zero
    (Tree.total (σ := signature) () leaf) (e.symm.trans z)

/-- 恒等射の核は操作イデアルである。 -/
theorem zero_closed : Closed trees (fun i => LinearMap.ker ((TensorStructure.Hom.id trees).onSort i)) :=
  closed_kernel (𝟙 trees)

/-- 入力だけを零にする候補。 -/
def oneSide : Family trees := fun s => cond s ⊤ ⊥

/-- 片側だけを消す部分加群族は閉じていない。 -/
theorem fails : ¬ Closed trees oneSide := by
  intro h
  have eq := h.total () (fun i => Tree.basis ℤ signature (fun _ => Unit) i.1 (leaf i))
    ⟨true,.here⟩ (Submodule.mem_top)
  exact node_ne eq

/-- 関係元が零だけならば、商上の評価で元の木を復元できる。 -/
theorem survives :
    let D := fun i => ({0} : Set (trees.carrier i))
    (generated trees D false).mkQ
      (trees.total () (fun i => Tree.basis ℤ signature (fun _ => Unit) i.1 (leaf i))) ≠ 0 := by
  intro D h
  have z : ∀ i, D i ⊆ LinearMap.ker ((TensorStructure.Hom.id trees).onSort i) := by
    rintro i x (rfl : x = 0)
    exact Submodule.zero_mem _
  have eq := congrArg (descend (𝟙 trees) z false) h
  rw [map_zero] at eq
  exact node_ne eq

end SHIGURE.Transport.Multilinear.Test
