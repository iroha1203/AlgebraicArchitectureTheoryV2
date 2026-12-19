import Formal.SHIGURE.Part5.Diagnostics.Three
import Formal.SHIGURE.Part5.Diagnostics.CellDual

/-!
# 定義16.1　セル系の三項の複体

## Implementation notes

出現を区別した双対微分を ShortComplex に入れる。次数 0、1 の微分を関数加群の射として読み出す。
-/

open CategoryTheory
universe u v
noncomputable section
namespace SHIGURE.Diagnostic.Cells

variable (K : Cells.{u}) (Λ : Type v) [CommRing Λ]

/-- 定義16.1 の一つのセル系のコチェインを三項にまとめる。 -/
def short : ShortComplex (ModuleCat.{max u v} Λ) :=
  ShortComplex.mk (ModuleCat.ofHom (K.d0 Λ)) (ModuleCat.ofHom (K.d1 Λ))
    (ModuleCat.hom_ext (K.d1_comp_d0 Λ))

/-- 定義16.1 の一つの可視部分系に使うコチェイン複体。 -/
def cochains : CochainComplex (ModuleCat.{max u v} Λ) ℤ := Three.complex (K.short Λ)

/-- 定義16.1 の第一微分は両端の差。 -/
theorem cochains_d_zero : (K.cochains Λ).d 0 1 = ModuleCat.ofHom (K.d0 Λ) :=
  Three.d_zero _

/-- 定義16.1 の第二微分は面の三辺の交代和。 -/
theorem cochains_d_one : (K.cochains Λ).d 1 2 = ModuleCat.ofHom (K.d1 Λ) :=
  Three.d_one _

end SHIGURE.Diagnostic.Cells
