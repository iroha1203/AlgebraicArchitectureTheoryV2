import Formal.SHIGURE.Part5.Spectral.FrameMatrix

/-!
# 定理D.8・16.32　自由な加群層の特性多項式のフレーム変更と基底変更

## Implementation notes

式 (6.4) の右作用の向きを保つため、加群層の自己射の合成を `End` の積に直してから
`mat` を適用する。試験射については第6章の自由加群層の比較同型で標準切断を追う。
幾何点での比較だけでは、冪零元のある基底での係数の一致を得られない。
-/

open CategoryTheory AlgebraicGeometry SHIGURE.RealizationFamilies
open SHIGURE.RealizationFamilies.Quotient

universe u
namespace SHIGURE.Diagnostic.Spectral

section Conjugation

variable (X : Scheme.{u}) (n : ℕ) (g : Aut (Marked.freeModuleSheaf X n))
  (A : End (Marked.freeModuleSheaf X n))

/-- 構成16.31 の行列表示の補題。式 (6.4) のフレーム変更 `g` により、
構成D.7 の階数 `n` の任意の自己射は右作用の共役で移る。 -/
theorem mat_conj :
    mat X n (g.hom ≫ A ≫ g.inv) =
      (freeSheafAutomorphismMulEquiv X n g)⁻¹.val * mat X n A *
        (freeSheafAutomorphismMulEquiv X n g).val := by
  rw [← End.mul_def, ← End.mul_def, map_mul, map_mul, mat_aut X n g,
    ← map_inv, ← mat_aut X n g⁻¹]
  rfl

/-- 定理D.8 の降下に用いる共役不変性。構成D.7 の自己射 `A` に対し、
式 (6.4) の任意のフレーム変更で特性多項式の全係数が一致する。 -/
theorem freeChar_conj :
    freeChar X n (g.hom ≫ A ≫ g.inv) = freeChar X n A := by
  rw [freeChar_eq, mat_conj, Matrix.charpoly_units_conj']
  rfl

end Conjugation

variable {X Y : Scheme.{u}} (f : Y ⟶ X) (n : ℕ) (A : End (Marked.freeModuleSheaf X n))

/-- 構成D.7 の行列表示の補題。定理D.8 の任意の試験射 `f` に沿って
階数 `n` の自己射を引き戻すと、各成分に大域切断の引き戻しが作用する。 -/
theorem mat_pullback :
    mat Y n ((SchemeDescent.freeModuleSheafPullbackIso f n).inv ≫
      (Scheme.Modules.pullback f).map A ≫ (SchemeDescent.freeModuleSheafPullbackIso f n).hom) =
        (mat X n A).map f.appTop.hom := by
  ext i j
  exact freeSheafMapPullback_globalBasis f n n A i j

/-- 定理D.8・16.32 の基底変更に用いる補題。構成D.7 の各特性多項式は、
任意の試験射 `f` による自己射の引き戻しと可換する。 -/
theorem freeChar_pullback :
    freeChar Y n ((SchemeDescent.freeModuleSheafPullbackIso f n).inv ≫
      (Scheme.Modules.pullback f).map A ≫ (SchemeDescent.freeModuleSheafPullbackIso f n).hom) =
        (freeChar X n A).map f.appTop.hom := by
  rw [freeChar_eq, mat_pullback, Matrix.charpoly_map]
  rfl

end SHIGURE.Diagnostic.Spectral
