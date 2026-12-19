import Formal.SHIGURE.Part5.Diagnostics.ScalarSquare
import Formal.SHIGURE.Part5.Diagnostics.CellHomology
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Equalizer

/-!
# 系16.16a　診断複体の閉元の係数拡大

## Implementation notes

`cohomologyIso` の商表示に用いる一次微分の核を直接扱う。次元の一致だけでは指定した閉元の
像を追えないため、平坦性による標準同型と、可視辺の座標同型を核に制限した同型を合成する。
-/

open CategoryTheory TensorProduct
universe u v w z r
noncomputable section
namespace SHIGURE.Diagnostic.Scalar
variable (𝕜 : Type r) [Field 𝕜] [CharZero 𝕜]
variable {S L : Type u} {W : L → Type v} {D : ReadingData S L W}
  {K : Cells.{z}} {T : Type w} (P : Input D K T)

/-- 系16.16a の五条件の同値性に用いる閉元の係数拡大。定義16.1 の有限データに対し、
実数体・複素数体に共通の標数零だけを使う。平坦性は有理数体上の自由性から従う。 -/
def expandKer : 𝕜 ⊗[ℚ] LinearMap.ker ((P.complex ℚ).d 1 2).hom ≃ₗ[𝕜]
    LinearMap.ker ((P.complex 𝕜).d 1 2).hom :=
  LinearMap.tensorKerEquiv 𝕜 𝕜 ((P.complex ℚ).d 1 2).hom ≪≫ₗ
    (expandE 𝕜 P).ofSubmodules _ _ (by
      ext x
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, LinearMap.mem_ker,
        ← (expandF 𝕜 P).map_eq_zero_iff, expand_one, LinearEquiv.apply_symm_apply])

/-- 系16.16a の `expandKer` の計算規則。定義16.1 の任意の有理閉元を可視辺の
座標で追跡し、構成16.12 の読取りとの照合に使う。 -/
theorem expandKer_tmul (t : 𝕜) (x : LinearMap.ker ((P.complex ℚ).d 1 2).hom) :
    (expandKer 𝕜 P (t ⊗ₜ[ℚ] x)).val = expandE 𝕜 P (t ⊗ₜ[ℚ] x.val) :=
  rfl

end SHIGURE.Diagnostic.Scalar
