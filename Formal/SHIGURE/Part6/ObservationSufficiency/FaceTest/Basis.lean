import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Coefficients
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Cellular
import Formal.SHIGURE.Part6.ObservationSufficiency.FaceTest.Visible

/-!
# 20.6 節　閉元の基底の構成

## Implementation notes

任意の有限表に対して、構成20.8 に面の番号を追加する。面の交代和行列を
補題19.6 で消去して得た自由座標ごとに、一次の閉元を復元できる。
番号の選択は安全性判定の外へ持ち出さない。
-/

namespace SHIGURE.LawSupport.FaceTest

open Diagnostic Smith Matrix
universe u r

/-- 有限セルの各次元の番号付け。 -/
structure Numbers (K : Cells.{u}) where
  /-- 頂点数。 -/
  vertices : ℕ
  /-- 辺数。 -/
  edges : ℕ
  /-- 面数。 -/
  faces : ℕ
  /-- 頂点番号。 -/
  v : Fin vertices ≃ K.V
  /-- 辺番号。 -/
  e : Fin edges ≃ K.E
  /-- 面番号。 -/
  f : Fin faces ≃ K.F

variable {K : Cells.{u}}

/-- 有限表から一時的な番号付けを計算する。 -/
def Index.numbers (b : Index K) : Trunc (Numbers K) := by
  letI := b.vertexEq
  letI := b.edgeEq
  letI := b.faceEq
  letI := b.vertices
  letI := b.edges
  letI := b.faces
  exact do
    let i ← Fintype.truncEquivFin K.V
    let j ← Fintype.truncEquivFin K.E
    let l ← Fintype.truncEquivFin K.F
    return ⟨_, _, _, i.symm, j.symm, l.symm⟩

namespace Numbers

variable (b : Numbers K) (k : Type r) [Field k] [DecidableEq k]

/-- 20.6 節で閉性を検査する三辺の交代和行列。 -/
def facesMatrix : Mat k b.faces b.edges := matrix b.e b.f (d₁ k K)

/-- 一次の閉元空間の基底数。 -/
def cycles := b.edges - (fieldForm (b.facesMatrix k)).diag.rank

/-- 閉元の基底に関する係数を読む。 -/
def cycleCoords : (K.E → k) →ₗ[k] (Fin (b.cycles k) → k) :=
  (coefficients (fieldForm (b.facesMatrix k))).comp (coords k b.e).toLinearMap

/-- 自由座標から閉元を作る。 -/
def cycle (t : Fin (b.cycles k) → k) : K.E → k :=
  (coords k b.e).symm ((fieldForm (b.facesMatrix k)).kernelMatrix *ᵥ t)

/-- 核の基底から作る辺関数は必ず閉じている。 -/
theorem cycle_closed (t : Fin (b.cycles k) → k) : d₁ k K (b.cycle k t) = 0 := by
  let y := (fieldForm (b.facesMatrix k)).kernelMatrix *ᵥ t
  have h : b.facesMatrix k *ᵥ y = 0 :=
    ((fieldForm (b.facesMatrix k)).kernelMatrix_iff _).mpr ⟨t, rfl⟩
  exact (coords k b.f).injective
    ((matrix_mulVec b.e b.f (d₁ k K) y).symm.trans (h.trans (map_zero _).symm))

/-- 復元した閉元には元の係数が対応する。 -/
theorem cycleCoords_cycle (t : Fin (b.cycles k) → k) :
    b.cycleCoords k (b.cycle k t) = t := by
  let f := fieldForm (b.facesMatrix k)
  change coefficients f (coords k b.e ((coords k b.e).symm (f.kernelMatrix *ᵥ t))) = t
  rw [LinearEquiv.apply_symm_apply]
  exact coefficients_kernelMatrix f t

/-- 任意の閉元が係数から復元される。 -/
theorem cycle_cycleCoords (x : K.E → k) (hx : d₁ k K x = 0) :
    b.cycle k (b.cycleCoords k x) = x := by
  have he : b.facesMatrix k *ᵥ coords k b.e x = 0 := by
    rw [facesMatrix, matrix_mulVec, LinearEquiv.symm_apply_apply, hx, map_zero]
  let f := fieldForm (b.facesMatrix k)
  change (coords k b.e).symm (f.kernelMatrix *ᵥ coefficients f (coords k b.e x)) = x
  rw [kernelMatrix_coefficients f _ he, LinearEquiv.symm_apply_apply]

end Numbers
end SHIGURE.LawSupport.FaceTest
