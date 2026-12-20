import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Primitive
import Formal.SHIGURE.Part5.Diagnostics.SpecifiedTorsor

/-!
# 定理20.14 と例20.15　零次コホモロジーの頂点表示

## Implementation notes

次数 −1 が零であることを使い、定理16.20 の同型で零次を頂点関数に戻す。
閉性を辺の端点で検査できるので、孤立頂点を含む領域でも同じ同型を使える。
-/

namespace SHIGURE.LawSupport

open Diagnostic
universe u r
noncomputable section
variable (K : Cells.{u}) (Λ : Type r) [Field Λ]

/-- 定理20.14 の零次の閉元を頂点関数の条件で表示する同型。 -/
def vertexKernel :
    LinearMap.ker (K.d0 Λ) ≃ₗ[Λ] LinearMap.ker ((K.cochains Λ).d 0 1).hom where
  toFun x := ⟨x.val, by rw [K.cochains_d_zero]; exact x.property⟩
  invFun x := ⟨x.val, by
    obtain ⟨x, h⟩ := x
    rw [K.cochains_d_zero] at h
    exact h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 定理20.14、例20.15 の各可視セル系の H⁰ を微分の消える頂点関数で書く。 -/
def vertexClass :
    LinearMap.ker (K.d0 Λ) ≃ₗ[Λ] ((K.cochains Λ).homology 0) :=
  (vertexKernel K Λ).trans (Specified.zeroEquiv (K.cochains Λ)
    (Three.isZero_X (K.short Λ) (-1) (by decide) (by decide) (by decide)))

/-- 頂点関数の類は定義16.1 の商に送ったもの。 -/
theorem vertexClass_apply (x : LinearMap.ker (K.d0 Λ)) :
    vertexClass K Λ x = classOf (K.cochains Λ) 0 (vertexKernel K Λ x) := rfl

/-- 定理20.14 の定数関数は閉元。 -/
def constantVertex : Λ →ₗ[Λ] LinearMap.ker (K.d0 Λ) where
  toFun c := ⟨fun _ => c, by
    rw [LinearMap.mem_ker]
    funext e
    rw [K.d0_apply]
    exact sub_self c⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- 例20.15 の連結な領域での零次の同型。定数関数の類を取る。 -/
def connectedClass (v : K.V)
    (h : ∀ (x : K.V → Λ), K.d0 Λ x = 0 → ∀ w, x w = x v) :
    Λ ≃ₗ[Λ] ((K.cochains Λ).homology 0) :=
  (LinearEquiv.ofBijective (constantVertex K Λ) ⟨
    fun _ _ e => congrFun (congrArg Subtype.val e) v,
    fun x => ⟨x.val v, Subtype.ext (funext (h x.val x.property)).symm⟩⟩).trans (vertexClass K Λ)

/-- 例20.15 で連結な領域の座標から得られる頂点関数は定数関数。 -/
theorem connectedClass_apply (v : K.V)
    (h : ∀ (x : K.V → Λ), K.d0 Λ x = 0 → ∀ w, x w = x v) (c : Λ) :
    connectedClass K Λ v h c = vertexClass K Λ (constantVertex K Λ c) := rfl

end
end SHIGURE.LawSupport
