import Formal.SHIGURE.Part5.Spectral.FrameMatrix
import Formal.SHIGURE.Part5.Geometry.RootScheme

/-!
# 構成D.7・16.31　階数一の恒等射の根

## Implementation notes

同じ大域切断環上の恒等射で、1 と 0 をその特性多項式に代入する。
さらに自由表示から得た多項式をそのまま補題D.6 の有限射の構成に渡す。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

open Polynomial
variable (B : Scheme.{u})

/-- 構成D.7 の階数一の恒等射は、指定した基底で z − 1 を与える。 -/
theorem freeChar_id_one :
    freeChar B 1 1 = X - 1 := by
  rw [freeChar_eq, map_one, Matrix.charpoly_one, Fintype.card_fin, pow_one]

/-- 構成16.31 の根の判定の実例。1 と 0 の区別にだけ非自明性を使う。 -/
theorem root_id_one [Nontrivial Γ(B, ⊤)] :
    (freeChar B 1 1).IsRoot 1 ∧ ¬ (freeChar B 1 1).IsRoot 0 := by
  rw [freeChar_id_one]
  simp [IsRoot.def]

/-- 構成D.7 の自由表示からアフィン化上の補題D.6 の有限射を得る。 -/
theorem finite_freeChar (n : ℕ) (A : End (Marked.freeModuleSheaf B n)) :
    IsFinite (FiniteRoot.projection (freeChar B n A)) :=
  FiniteRoot.isFinite_projection (freeChar_monic B n A)

end SHIGURE.Diagnostic.Spectral
