import Formal.SHIGURE.Part5.Geometry.RootCoordinates
import Formal.SHIGURE.Part5.Geometry.RootSquare

/-!
# 補題D.1・D.6　根代数のテンソル積表示と係数変更

## Implementation notes

冪等元の座標にはスカラー拡大した基底を、幾何ファイバーの点には係数変更した
多項式の商を使う。二つの表示をテンソル積の普遍性から結び、逆写像の存在は
`existsUnique_lift_map` から得る。根を列挙して比較すると冪零元の作用が失われる。
この比較自体にはモニック性を要しない。
-/

open Polynomial
open scoped TensorProduct
noncomputable section
namespace SHIGURE.FiniteRoot

variable {A : Type*} [CommRing A] (P : A[X]) (B : Type*) [CommRing B] [Algebra A B]

/-- 補題D.6 の係数変更後の商への標準射。可換環上なので左右の像は可換である。 -/
private def tensorHom :
    B ⊗[A] AdjoinRoot P →ₐ[B] AdjoinRoot (P.map (algebraMap A B)) :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B _)
    (AdjoinRoot.mapAlgHom (Algebra.ofId A B) P (P.map (algebraMap A B)) dvd_rfl)

/-- 補題D.6 の標準射の純テンソルへの作用。左右の構造射の積を取る。 -/
private theorem tensorHom_tmul (x : B) (y : AdjoinRoot P) :
    tensorHom P B (x ⊗ₜ[A] y) =
      AdjoinRoot.of (P.map (algebraMap A B)) x *
        AdjoinRoot.map (algebraMap A B) P (P.map (algebraMap A B)) dvd_rfl y := rfl

/-- 補題D.6 の代数表示の比較。任意の係数変更に対する押し出しの普遍性から
標準射の逆を得る。 -/
private theorem tensorHom_bijective : Function.Bijective (tensorHom P B) := by
  let i : AdjoinRoot P →ₐ[A] B ⊗[A] AdjoinRoot P := Algebra.TensorProduct.includeRight
  let j := algebraMap B (B ⊗[A] AdjoinRoot P)
  obtain ⟨w, ⟨hi, hj⟩, _⟩ := existsUnique_lift_map P (algebraMap A B) i.toRingHom j
    (i.comp_algebraMap.trans (IsScalarTower.algebraMap_eq A B _))
  have h₁ (x : B) : w (AdjoinRoot.of (P.map (algebraMap A B)) x) = x ⊗ₜ[A] 1 :=
    DFunLike.congr_fun hj x
  have h₂ (y : AdjoinRoot P) :
      w (AdjoinRoot.map (algebraMap A B) P (P.map (algebraMap A B)) dvd_rfl y) =
        1 ⊗ₜ[A] y := DFunLike.congr_fun hi y
  refine Function.bijective_iff_has_inverse.mpr ⟨w, ?_, ?_⟩
  · intro x
    induction x with
    | zero => simp
    | tmul x y =>
      rw [tensorHom_tmul, map_mul, h₁, h₂, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  · have hw : (tensorHom P B).toRingHom.comp w = RingHom.id _ := by
      apply AdjoinRoot.ringHom_ext
      · ext x
        change tensorHom P B (w (AdjoinRoot.of _ x)) = AdjoinRoot.of _ x
        rw [h₁, tensorHom_tmul, map_one, mul_one]
      · change tensorHom P B (w (AdjoinRoot.root _)) = AdjoinRoot.root _
        have hr := h₂ (AdjoinRoot.root P)
        rw [AdjoinRoot.map_root] at hr
        rw [hr, tensorHom_tmul, map_one, one_mul, AdjoinRoot.map_root]
    exact fun x => DFunLike.congr_fun hw x

/-- 補題D.1・D.6 の根代数のスカラー拡大と、係数変更した多項式の根代数の同型。
本文の任意の環準同型を代数構造で指定する。 -/
def tensorEquiv :
    B ⊗[A] AdjoinRoot P ≃ₐ[B] AdjoinRoot (P.map (algebraMap A B)) :=
  AlgEquiv.ofBijective (tensorHom P B) (tensorHom_bijective P B)

variable {B} {C : Type*} [CommRing C] [Algebra A C]

/-- 補題D.6 の `tensorEquiv` で係数と元の根代数の元を同時に送る計算式。 -/
theorem tensorEquiv_tmul (x : B) (y : AdjoinRoot P) :
    tensorEquiv P B (x ⊗ₜ[A] y) =
      AdjoinRoot.of (P.map (algebraMap A B)) x *
        AdjoinRoot.map (algebraMap A B) P (P.map (algebraMap A B)) dvd_rfl y :=
  tensorHom_tmul P B x y

/-- 補題D.6 の二段の係数変更で、代数準同型が元の係数を保つことから
`AdjoinRoot.map` の整除条件を得る。 -/
theorem map_dvd_map (g : B →ₐ[A] C) :
    P.map (algebraMap A C) ∣ (P.map (algebraMap A B)).map g.toRingHom := by
  rw [Polynomial.map_map, show g.toRingHom.comp (algebraMap A B) = algebraMap A C from
    g.comp_algebraMap]

/-- 補題D.6 の任意の係数変更の間の射に対する自然性。冪等元の座標で用いる
テンソル積上の写像と、根代数の商表示での係数変更が可換となる。 -/
theorem tensorEquiv_map (g : B →ₐ[A] C) (z : B ⊗[A] AdjoinRoot P) :
    tensorEquiv P C (Algebra.TensorProduct.map g (AlgHom.id A (AdjoinRoot P)) z) =
      AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) (tensorEquiv P B z) := by
  induction z with
  | zero => simp
  | tmul x y =>
    have hn : (AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g)).comp
        (AdjoinRoot.map (algebraMap A B) P (P.map (algebraMap A B)) dvd_rfl) =
        AdjoinRoot.map (algebraMap A C) P (P.map (algebraMap A C)) dvd_rfl := by
      ext <;> simp
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tensorEquiv_tmul,
      tensorEquiv_tmul, map_mul, AdjoinRoot.map_of, ← RingHom.comp_apply _ _ y, hn]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- 補題D.6 の係数変更後の根代数を、冪等元の座標を計算するテンソル積へ戻す自然性。
順方向の `tensorEquiv_map` を用いる。 -/
theorem tensorEquiv_symm_map (g : B →ₐ[A] C) (z : AdjoinRoot (P.map (algebraMap A B))) :
    (tensorEquiv P C).symm (AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) z) =
      Algebra.TensorProduct.map g (AlgHom.id A (AdjoinRoot P)) ((tensorEquiv P B).symm z) := by
  apply (tensorEquiv P C).injective
  rw [AlgEquiv.apply_symm_apply, tensorEquiv_map, AlgEquiv.apply_symm_apply]

variable {P} {ι : Type*} [Fintype ι] (e : Module.Basis ι A (AdjoinRoot P))

/-- 補題D.6 の根代数の座標を係数変更したときの計算式。
本文の有限基底はモニックな場合に `AdjoinRoot.powerBasis'` の基底を選べる。 -/
theorem coordinates_tensorEquiv_symm_map (g : B →ₐ[A] C)
    (z : AdjoinRoot (P.map (algebraMap A B))) :
    coordinates e C ((tensorEquiv P C).symm
      (AdjoinRoot.map g.toRingHom _ _ (map_dvd_map P g) z)) =
      g ∘ coordinates e B ((tensorEquiv P B).symm z) := by
  rw [tensorEquiv_symm_map, coordinates_map]

/-- 補題D.6 の有限基底で書いた方程式の消滅は、係数変更後の商における
冪等性と同値。基底には本文のモニック性から得る有限基底を使用できる。 -/
theorem equations_tensorEquiv_symm_zero_iff (z : AdjoinRoot (P.map (algebraMap A B))) :
    equations e (coordinates e B ((tensorEquiv P B).symm z)) = 0 ↔ IsIdempotentElem z := by
  rw [equations_zero_iff, IsIdempotentElem, IsIdempotentElem, ← map_mul,
    (tensorEquiv P B).symm.injective.eq_iff]

end SHIGURE.FiniteRoot
