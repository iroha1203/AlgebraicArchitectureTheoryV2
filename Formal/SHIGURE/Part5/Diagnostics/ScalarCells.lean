import Formal.SHIGURE.Part5.Diagnostics.ScalarCoords

/-!
# 系16.16a　可視セルの各次数の係数の拡大

## Implementation notes

診断複体の実際の各項に座標同型を与える。任意の可視セルで評価できる形にそろえ、退化や空支持があっても同じ式を用いる。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

/-- 系16.16a で第零次の係数を拡大する。添字は定義16.1 の可視頂点と発生ラベル。 -/
def expandV : 𝕜 ⊗[ℚ] ((P.complex ℚ).X 0) ≃ₗ[𝕜] (P.complex 𝕜).X 0 :=
  letI := P.finite_labels
  coords 𝕜 (fun a => (P.visible a).V)

/-- 系16.16a の可視頂点上の純テンソルの評価式。 -/
theorem expandV_tmul (t : 𝕜) (x : Family.C0 P.visible ℚ) (a) (y : (P.visible a).V) :
    expandV 𝕜 P (t ⊗ₜ[ℚ] x) a y = (x a y : 𝕜) * t :=
  letI := P.finite_labels
  coords_tmul 𝕜 (fun b => (P.visible b).V) t x a y

/-- 系16.16a で第一次の係数を拡大する。添字は定義16.1 の可視辺と発生ラベル。 -/
def expandE : 𝕜 ⊗[ℚ] ((P.complex ℚ).X 1) ≃ₗ[𝕜] (P.complex 𝕜).X 1 :=
  letI := P.finite_labels
  coords 𝕜 (fun a => (P.visible a).E)

/-- 系16.16a の可視辺上の純テンソルの評価式。 -/
theorem expandE_tmul (t : 𝕜) (x : Family.C1 P.visible ℚ) (a) (y : (P.visible a).E) :
    expandE 𝕜 P (t ⊗ₜ[ℚ] x) a y = (x a y : 𝕜) * t :=
  letI := P.finite_labels
  coords_tmul 𝕜 (fun b => (P.visible b).E) t x a y

/-- 系16.16a で第二次の係数を拡大する。添字は定義16.1 の可視面と発生ラベル。 -/
def expandF : 𝕜 ⊗[ℚ] ((P.complex ℚ).X 2) ≃ₗ[𝕜] (P.complex 𝕜).X 2 :=
  letI := P.finite_labels
  coords 𝕜 (fun a => (P.visible a).F)

/-- 系16.16a の可視面上の純テンソルの評価式。 -/
theorem expandF_tmul (t : 𝕜) (x : Family.C2 P.visible ℚ) (a) (y : (P.visible a).F) :
    expandF 𝕜 P (t ⊗ₜ[ℚ] x) a y = (x a y : 𝕜) * t :=
  letI := P.finite_labels
  coords_tmul 𝕜 (fun b => (P.visible b).F) t x a y

end SHIGURE.Diagnostic.Scalar
