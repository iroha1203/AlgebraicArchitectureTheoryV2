import Formal.SHIGURE.Part5.Transport.MateFreeGenerator

/-!
# 例15.2a　純テンソル上の混合比較

## Implementation notes

単位的結合代数で生成元の積の順序を保つため、各係数と生成元を対にしたリストを使う。
長さを固定したテンソル冪への変換を介さず、空リストも含めて `TensorAlgebra` の積を計算する。
設定15.1 の向きでは係数を一つに集める写像が `sigma` の逆射に当たる。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a の環射 `b` と加群 `M` に対する `sigma` の API 補題。
係数 1 の式 `sigma_generator` を S 線形性で任意の係数に拡張する。 -/
theorem sigma_tmul_generator (M : ModuleCat.{u} R) (s : S) (x : M) :
    letI := b.toAlgebra
    (sigma b).hom.app M (s ⊗ₜ[R] TensorAlgebra.ι R x) =
      TensorAlgebra.ι S (s ⊗ₜ[R] x) := by
  letI := b.toAlgebra
  let f : S ⊗[R] TensorAlgebra R M →ₐ[S] TensorAlgebra S (S ⊗[R] M) :=
    ((sigma b).hom.app M).hom
  have h : f ((1 : S) ⊗ₜ[R] TensorAlgebra.ι R x) =
      TensorAlgebra.ι S ((1 : S) ⊗ₜ[R] x) := sigma_generator b M x
  have hs := congrArg (s • ·) h
  simp only [← map_smul f, ← map_smul (TensorAlgebra.ι S), TensorProduct.smul_tmul',
    smul_eq_mul, mul_one] at hs
  exact hs

/-- 例15.2a の順方向の同型の計算式。本文の環射 `b` と加群 `M` に対し、
任意の係数と元の列に沿って係数の積を各生成元に配る。 -/
theorem sigma_tmul_prod (M : ModuleCat.{u} R) (l : List (S × M)) :
    letI := b.toAlgebra
    (sigma b).hom.app M
        ((l.map Prod.fst).prod ⊗ₜ[R] (l.map fun p => TensorAlgebra.ι R p.2).prod) =
      (l.map fun p => TensorAlgebra.ι S (p.1 ⊗ₜ[R] p.2)).prod := by
  letI := b.toAlgebra
  induction l with
  | nil => exact map_one ((sigma b).hom.app M).hom
  | cons p l ih =>
    simp only [List.map_cons, List.prod_cons, ← Algebra.TensorProduct.tmul_mul_tmul]
    exact (map_mul ((sigma b).hom.app M).hom _ _).trans
      (congrArg₂ (· * ·) (sigma_tmul_generator b M p.1 p.2) ih)

/-- 例15.2a の係数を掛け合わせる式。本文の環射 `b` と加群 `M` に対し、
混合比較の逆射は任意の純テンソルの係数をまとめ、空積では `1 ⊗ 1` を返す。 -/
theorem sigma_inv_prod_tmul (M : ModuleCat.{u} R) (l : List (S × M)) :
    letI := b.toAlgebra
    (sigma b).inv.app M (l.map fun p => TensorAlgebra.ι S (p.1 ⊗ₜ[R] p.2)).prod =
      (l.map Prod.fst).prod ⊗ₜ[R] (l.map fun p => TensorAlgebra.ι R p.2).prod := by
  letI := b.toAlgebra
  exact (congrArg ((sigma b).inv.app M) (sigma_tmul_prod b M l).symm).trans
    (AlgCat.inv_hom_apply S ((sigma b).app M) _)

end SHIGURE.Transport.Beck.Free
