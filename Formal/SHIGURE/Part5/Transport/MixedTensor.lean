import Formal.SHIGURE.Part5.Transport.MixedDelta

/-!
# 命題14.6c　混合比較と純テンソル

## Implementation notes

係数 1 での比較から延長後の線形性で係数倍を得る。逆写像の計算は
同型の打ち消しと、商における葉の挿入の線形性を用いる。有限和の表示が
変わっても同じ写像の値に等しい。
-/

open CategoryTheory SHIGURE.TensorRealization SHIGURE.SemanticChanges.TensorTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Multilinear.Mixed

variable {k : Type u} [CommRing k] {P Q : SemanticChanges.TensorTheory.Presentation k}
  {A B C : CommAlgCat.{u} k} (i : SemanticChanges.TensorTheory.Interpretation P Q)
  (p : SingleOutput P) (q : SingleOutput Q) (b : A ⟶ B)

/-- 任意の係数は 1 を付けた元のスカラー倍として扱える。 -/
private theorem tensor_one {X : ModuleCat.{u} A} {Y : ModuleCat.{u} B} [Algebra A B]
    (f : B ⊗[A] X →ₗ[B] Y) (r : B) (x : X) :
    f (r ⊗ₜ[A] x) = r • f ((1 : B) ⊗ₜ[A] x) := by
  rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

/-- 命題14.6c の混合比較の生成元での公式。 -/
theorem delta_apply (M : Models P A) (s) (x : M.obj.carrier s) (r : B) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((delta i p q b).hom.app M).hom.onSort (i.onSort s)
      (r ⊗ₜ[A] Relative.image i M s x) =
      r • Relative.image i ((coefficientChange P b).obj M) s ((1 : B) ⊗ₜ[A] x) := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  exact (tensor_one (X := (Relative.model i M q).obj.carrier (i.onSort s))
    (Y := ((Relative.left i q B).obj ((coefficientChange P b).obj M)).obj.carrier (i.onSort s))
    (((delta i p q b).hom.app M).hom.onSort (i.onSort s)) r (Relative.image i M s x)).trans
    (congrArg (r • ·) (delta_one i p q b M s x))

/-- 係数を拡張した側で葉に純テンソルを入れてから比較の逆を適用する。 -/
theorem inv_apply (M : Models P A) (s) (x : M.obj.carrier s) (r : B) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((delta i p q b).inv.app M).hom.onSort (i.onSort s)
      (Relative.image i ((coefficientChange P b).obj M) s (r ⊗ₜ[A] x)) =
      r ⊗ₜ[A] Relative.image i M s x := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  have z := tensor_one (X := M.obj.carrier s)
    (Y := ((Relative.left i q B).obj ((coefficientChange P b).obj M)).obj.carrier (i.onSort s))
    (Relative.insert i ((coefficientChange P b).obj M) s) r x
  have e := (delta_apply i p q b M s x r).trans z.symm
  refine (congrArg (((delta i p q b).inv.app M).hom.onSort (i.onSort s)) e.symm).trans ?_
  exact congrArg (fun f => f.hom.onSort (i.onSort s) (r ⊗ₜ[A] Relative.image i M s x))
    ((delta i p q b).hom_inv_id_app M)

/-- 命題14.6c の逆写像の有限和での公式。 -/
theorem inv_sum (M : Models P A) (s) {ι : Type*} (t : Finset ι)
    (x : ι → M.obj.carrier s) (r : ι → B) :
    letI : Algebra A B := b.hom.toRingHom.toAlgebra
    ((delta i p q b).inv.app M).hom.onSort (i.onSort s)
      (Relative.image i ((coefficientChange P b).obj M) s (∑ j ∈ t, r j ⊗ₜ[A] x j)) =
      ∑ j ∈ t, r j ⊗ₜ[A] Relative.image i M s (x j) := by
  letI : Algebra A B := b.hom.toRingHom.toAlgebra
  let f := ((delta i p q b).inv.app M).hom.onSort (i.onSort s)
  let g := Relative.insert i ((coefficientChange P b).obj M) s
  change (f.comp g) (∑ j ∈ t, r j ⊗ₜ[A] x j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => inv_apply i p q b M s (x j) (r j)

end SHIGURE.Transport.Multilinear.Mixed
