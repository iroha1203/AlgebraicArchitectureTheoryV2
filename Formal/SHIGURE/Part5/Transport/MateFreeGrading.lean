import Formal.SHIGURE.Part5.Transport.MateFreeWords
import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower

/-!
# 例15.2a　テンソルべきの直和表示と各次数での比較

## Implementation notes

本文の左随伴の値に mathlib の `TensorAlgebra.equivDirectSum` を適用する。
代数同型として表示を取り、積と単位を保つことも記録する。
各次数の挿入には `DirectSum.of` を用い、`PiTensorProduct.tprod` で表した
純テンソルと `alpha_prod_ι` の順序付き積を対応させる。
-/

open CategoryTheory
open scoped DirectSum TensorProduct

universe u

namespace SHIGURE.Transport.Beck.Free

variable {R S : Type u} [CommRing R] [CommRing S]

/-- 例15.2a の左随伴の直和表示。本文の可換環 R と任意の R 加群 M から、
テンソルべきの直和への代数同型を取る。 -/
noncomputable def grading (M : ModuleCat.{u} R) :
    (extend R).obj M ≃ₐ[R] ⨁ n, ⨂[R]^n M :=
  TensorAlgebra.equivDirectSum (R := R) (M := M)

/-- 例15.2a の `grading` の API 補題。本文の R 加群 M の任意の n 個の元について、
第 n 成分に入れた純テンソルは左随伴の値の中で生成元の積になる。 -/
theorem grading_symm_of_tprod (M : ModuleCat.{u} R) {n : ℕ} (x : Fin n → M) :
    (grading M).symm (DirectSum.of _ n (PiTensorProduct.tprod R x)) =
      (List.ofFn fun i => TensorAlgebra.ι R (x i)).prod :=
  TensorAlgebra.ofDirectSum_of_tprod (R := R) x

/-- 例15.2a の `freeHom` の API 補題。本文の線形写像 f の一意な延長を
第 n 成分の純テンソルで評価する。加群 M、単位付き結合代数 A、元の列は任意。 -/
theorem freeHom_symm_of_tprod {M : ModuleCat.{u} R} {A : AlgCat.{u} R}
    (f : M ⟶ (underlying R).obj A) {n : ℕ} (x : Fin n → M) :
    (freeHom M A).symm f ((grading M).symm (DirectSum.of _ n (PiTensorProduct.tprod R x))) =
      (List.ofFn fun i => (show A from f (x i))).prod := by
  rw [grading_symm_of_tprod]
  exact freeHom_symm_prod_ι f x

/-- 例15.2a の比較の直和表示。本文の環射 b と S 加群 X に対し、定理15.2 の mate は
任意の第 n 成分の純テンソルを、同じ n 個の元から作った S 上の純テンソルに送る。 -/
theorem grading_alpha_of_tprod (b : R →+* S) (X : ModuleCat.{u} S) {n : ℕ} (x : Fin n → X) :
    grading X ((alpha b).app X
      ((grading ((ModuleCat.restrictScalars b).obj X)).symm
        (DirectSum.of _ n (PiTensorProduct.tprod R
          (show Fin n → (ModuleCat.restrictScalars b).obj X from x))))) =
      DirectSum.of _ n (PiTensorProduct.tprod S x) := by
  apply (grading X).symm.injective
  rw [AlgEquiv.symm_apply_apply, grading_symm_of_tprod, grading_symm_of_tprod]
  exact alpha_prod_ι b X x

end SHIGURE.Transport.Beck.Free
