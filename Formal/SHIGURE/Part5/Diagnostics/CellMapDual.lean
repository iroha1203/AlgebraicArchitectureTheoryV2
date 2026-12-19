import Formal.SHIGURE.Part5.Diagnostics.CellMapComp
import Formal.SHIGURE.Part5.Diagnostics.CellComplex

/-!
# 命題16.2　セル対応の自由チェイン写像と双対

定義16.1 の有限セル系と任意の診断係数環を使い、命題16.2 の条件 1・2 から
一つのセル系について比較を作る。可視部分系の間にこの結果を適用できる。

## Implementation notes

頂点も常に像を持つセルとして扱い、全次数で同じ自由加群の線形延長を使う。
これにより、退化を含む合成を基底上で一度だけ計算すればよい。
コチェインの座標ごとに線形性と可換性を証明する方法では、本文のチェイン写像
との同定が別途必要になるため、定義16.1 の双対化 `Cells.pull` から構成する。
-/

open CategoryTheory Finsupp

universe u v

noncomputable section

namespace SHIGURE.Diagnostic.CellMap

section Push

variable (Λ : Type v) [CommRing Λ] {X Y Z : Type*}

/-- 命題16.2 の自由チェイン上の写像。各セルの像または退化記号を線形に延長する。 -/
def push (g : X → Option Y) : (X →₀ Λ) →ₗ[Λ] (Y →₀ Λ) :=
  linearCombination Λ fun x => atom Λ (g x)

/-- 命題16.2 の `push` の基底公式。任意の係数環で退化を零として扱う。 -/
theorem push_single (g : X → Option Y) (x : X) :
    push Λ g (single x 1) = atom Λ (g x) := by
  rw [push, linearCombination_single, one_smul]

/-- 命題16.2 の合成で、先の段階で既に退化したセルにも使える `push` の公式。 -/
theorem push_atom (g : X → Option Y) (x : Option X) :
    push Λ g (atom Λ x) = atom Λ (x.bind g) := by
  cases x with
  | none => exact map_zero _
  | some a => exact push_single Λ g a

/-- 命題16.2 の恒等比較。すべての基底を保持すると自由加群の恒等写像になる。 -/
theorem push_some : push Λ (some : X → Option X) = LinearMap.id := by
  apply (llift (X →₀ Λ) Λ Λ X).symm.injective
  funext x
  exact push_single Λ some x

/-- 命題16.2 の二段階の比較。セルの像の合成は自由チェインの合成を与える。 -/
theorem push_bind (g : X → Option Y) (h : Y → Option Z) :
    push Λ (fun x => (g x).bind h) = (push Λ h).comp (push Λ g) := by
  apply (llift (Z →₀ Λ) Λ Λ X).symm.injective
  funext x
  rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, push_single,
    push_single, push_atom]

/-- 命題16.2 の `push` の双対を任意の診断係数の関数で評価する。 -/
theorem pull_push_apply (g : X → Option Y) (z : Y → Λ) (x : X) :
    Cells.pull (push Λ g) z x = ((g x).map z).getD 0 := by
  rw [Cells.pull_apply, push_single]
  cases g x <;> simp

/-- 命題16.2 の恒等比較を各次数で双対化するための補題。 -/
private theorem pull_push_some :
    Cells.pull (push Λ (some : X → Option X)) = LinearMap.id := by
  rw [push_some, Cells.pull_id]

/-- 命題16.2 の各次数における合成の順序は双対化により反転する。 -/
private theorem pull_push_bind (g : X → Option Y) (h : Y → Option Z) :
    Cells.pull (push Λ (fun x => (g x).bind h)) =
      (Cells.pull (push Λ g)).comp (Cells.pull (push Λ h)) := by
  rw [push_bind, Cells.pull_comp]

end Push

variable {K M N : Cells.{u}} (m : CellMap K M) (n : CellMap M N)
  (Λ : Type v) [CommRing Λ] (hm : m.Compatible) (hn : n.Compatible)

include hm in
/-- 命題16.2 の条件 1 から得る第一微分との可換性。退化辺の両端の像が相殺する。 -/
theorem boundary1_push :
    (M.boundary1 Λ).comp (push Λ m.e) =
      (push Λ (some ∘ m.v)).comp (K.boundary1 Λ) := by
  apply (llift (M.V →₀ Λ) Λ Λ K.E).symm.injective
  funext e
  rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    push_single, Cells.boundary1_single, map_sub, push_single, push_single]
  cases he : m.e e with
  | none => simp [hm.collapse e he]
  | some b =>
    obtain ⟨hs, ht⟩ := hm.edge e b he
    simp [Cells.boundary1_single, hs, ht]

include hm in
/-- 命題16.2 の条件 2 から得る第二微分との可換性。退化面の整数零和を係数環に移す。 -/
theorem boundary2_push :
    (M.boundary2 Λ).comp (push Λ m.f) = (push Λ m.e).comp (K.boundary2 Λ) := by
  apply (llift (M.E →₀ Λ) Λ Λ K.F).symm.injective
  funext f
  rw [llift_symm_apply, llift_symm_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    push_single, Cells.boundary2_single, map_add, map_sub, push_single, push_single, push_single]
  cases hf : m.f f with
  | none => rw [atom_none, map_zero, cancel_changeRing Λ (hm.cancel f hf)]
  | some b =>
    obtain ⟨h₀₁, h₀₂, h₁₂⟩ := hm.face f b hf
    rw [atom_some, Cells.boundary2_single, h₀₁, h₀₂, h₁₂]
    rfl

/-- 命題16.2 の条件 1・2 を満たすセル対応から、双対化で短複体の射を得る。 -/
def shortMap (hm : m.Compatible) : M.short Λ ⟶ K.short Λ where
  τ₁ := ModuleCat.ofHom (Cells.pull (push Λ (some ∘ m.v)))
  τ₂ := ModuleCat.ofHom (Cells.pull (push Λ m.e))
  τ₃ := ModuleCat.ofHom (Cells.pull (push Λ m.f))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    change (Cells.pull (K.boundary1 Λ)).comp (Cells.pull (push Λ (some ∘ m.v))) =
      (Cells.pull (push Λ m.e)).comp (Cells.pull (M.boundary1 Λ))
    rw [← Cells.pull_comp, ← Cells.pull_comp, m.boundary1_push Λ hm]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    change (Cells.pull (K.boundary2 Λ)).comp (Cells.pull (push Λ m.e)) =
      (Cells.pull (push Λ m.f)).comp (Cells.pull (M.boundary2 Λ))
    rw [← Cells.pull_comp, ← Cells.pull_comp, m.boundary2_push Λ hm]

/-- 命題16.2 の `shortMap` の頂点座標。細頂点の像で粗側の関数を評価する。
条件 1・2 の証明 `hm` は短複体の射の構成に使い、頂点での値は頂点写像だけで決まる。 -/
theorem shortMap_τ₁_apply (x : M.V → Λ) (i : K.V) :
    (m.shortMap Λ hm).τ₁ x i = x (m.v i) :=
  pull_push_apply Λ (some ∘ m.v) x i

/-- 命題16.2 の `shortMap` の辺座標。像を持つ辺ではその値を取り、退化辺では零となる。
条件 1・2 の証明 `hm` は短複体の射の構成に使い、辺での値は辺の像だけで決まる。 -/
theorem shortMap_τ₂_apply (z : M.E → Λ) (e : K.E) :
    (m.shortMap Λ hm).τ₂ z e = ((m.e e).map z).getD 0 :=
  pull_push_apply Λ m.e z e

/-- 命題16.2 の `shortMap` の面座標。整数零和を満たす退化面では零となる。
条件 1・2 の証明 `hm` は短複体の射の構成に使い、面での値は面の像だけで決まる。 -/
theorem shortMap_τ₃_apply (z : M.F → Λ) (f : K.F) :
    (m.shortMap Λ hm).τ₃ z f = ((m.f f).map z).getD 0 :=
  pull_push_apply Λ m.f z f

/-- 命題16.2 の恒等則。恒等対応の整合性は `compatible_identity` から得る。 -/
theorem shortMap_identity (K : Cells.{u}) (Λ : Type v) [CommRing Λ] :
    (identity K).shortMap Λ (compatible_identity K) = 𝟙 (K.short Λ) := by
  apply ShortComplex.hom_ext
  · exact ModuleCat.hom_ext (pull_push_some (X := K.V) Λ)
  · exact ModuleCat.hom_ext (pull_push_some (X := K.E) Λ)
  · exact ModuleCat.hom_ext (pull_push_some (X := K.F) Λ)

/-- 命題16.2 の合成則。二対応の条件 1・2 から合成の整合性を導出して双対化する。 -/
theorem shortMap_thenMap :
    (m.thenMap n).shortMap Λ (hm.thenMap hn) = n.shortMap Λ hn ≫ m.shortMap Λ hm := by
  apply ShortComplex.hom_ext
  · exact ModuleCat.hom_ext (pull_push_bind Λ (some ∘ m.v) (some ∘ n.v))
  · exact ModuleCat.hom_ext (pull_push_bind Λ m.e n.e)
  · exact ModuleCat.hom_ext (pull_push_bind Λ m.f n.f)

end SHIGURE.Diagnostic.CellMap
