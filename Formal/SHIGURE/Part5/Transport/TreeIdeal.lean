import Formal.SHIGURE.Part5.Transport.TreeFree

/-!
# 構成14.6b　操作イデアルと生成

## Implementation notes

任意加群に値を取るテンソル構造について、一つの入力が部分加群に属すれば
出力も属するという条件を課す。生成された族は全ての候補の各 sort での交差とし、
後で評価写像の核に適用するため任意の関係元に対する最小性を示す。
-/

open CategoryTheory
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear

variable {R : Type u} [CommRing R] {σ : Signature.{u}} (A : TensorStructure R σ)

/-- 各担体の部分加群の族。 -/
abbrev Family := ∀ s, Submodule R (A.carrier s)

/-- どれか一つの入力が部分加群に入るときの閉性。零入力には条件を課さない。 -/
structure Closed (J : Family A) : Prop where
  /-- 原始操作の閉性。 -/
  total (f : σ.Total) (x : ∀ i : TensorPosition (σ.totalArity f).inputs, A.carrier i.1)
      (i : TensorPosition (σ.totalArity f).inputs) :
    x i ∈ J i.1 → A.total f x ∈ J (σ.totalArity f).output
  /-- 可変出力の量についても同じ閉性を用いる。 -/
  quantity (q : σ.Quantity) (x : ∀ i : TensorPosition (σ.quantityArity q).inputs, A.carrier i.1)
      (i : TensorPosition (σ.quantityArity q).inputs) :
    x i ∈ J i.1 → A.quantity q x ∈ J (σ.quantityArity q).output

variable (D : ∀ s, Set (A.carrier s))

/-- 全ての関係元を含む操作イデアルの交差。 -/
def generated : Family A := fun s =>
  ⨅ (J : Family A) (_ : Closed A J) (_ : ∀ i, D i ⊆ J i), J s

/-- 生成された部分加群に入ることを全ての候補で調べる。 -/
theorem generated_mem {s} {x : A.carrier s} :
    x ∈ generated A D s ↔
      ∀ J : Family A, Closed A J → (∀ i, D i ⊆ J i) → x ∈ J s := by
  simp only [generated,Submodule.mem_iInf]

/-- 交差は指定された関係元を含む。 -/
theorem contains (s) : D s ⊆ generated A D s :=
  fun _ h => (generated_mem A D).mpr fun _ _ d => d s h

/-- 交差が各操作について閉じる。 -/
theorem closed_generated : Closed A (generated A D) where
  total f x i h := (generated_mem A D).mpr fun J c d =>
    c.total f x i ((generated_mem A D).mp h J c d)
  quantity q x i h := (generated_mem A D).mpr fun J c d =>
    c.quantity q x i ((generated_mem A D).mp h J c d)

/-- 全ての指定元を含む任意の操作イデアルへの包含。 -/
theorem least {J : Family A} (c : Closed A J) (d : ∀ i, D i ⊆ J i) :
    generated A D ≤ J :=
  fun _ _ h => (generated_mem A D).mp h J c d

/-- 生成された族の一意性。 -/
theorem unique_generated :
    ∃! J : Family A, Closed A J ∧ (∀ i, D i ⊆ J i) ∧
      ∀ K : Family A, Closed A K → (∀ i, D i ⊆ K i) → J ≤ K :=
  ⟨generated A D,⟨closed_generated A D,contains A D,fun _ => least A D⟩,
    fun _ h => le_antisymm (h.2.2 _ (closed_generated A D) (contains A D))
      (least A D h.1 h.2.1)⟩

end SHIGURE.Transport.Multilinear
