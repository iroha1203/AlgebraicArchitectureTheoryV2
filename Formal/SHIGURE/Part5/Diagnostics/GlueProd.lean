import Formal.SHIGURE.Part5.Diagnostics.ConeProduct
import Mathlib.Algebra.Homology.HomologicalComplexBiprod

/-!
# 定理16.24　式 (16.24a) の直和と差制限

## Implementation notes

二領域の複体の直和に Mathlib の `biprod` を使い、各次数で射影と包含を評価する。
対を項とする別の複体を作ると、短完全列の中項との同型を介して制限を移す必要がある。
ここでは二つの射影をそのまま順写像とし、包含の和が逆になることを直和の恒等式から示す。

式 (16.24a) の二領域と和・交差に対応する複体、制限写像、整数次数を任意に取る。
係数は定義16.1 の可換環で十分であり、定理16.24 の体の場合を含む。
直和の存在は Mathlib の加群圏と複体のインスタンスから従う。
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

namespace SHIGURE.Diagnostic.Gluing

universe r u

variable {Λ : Type r} [CommRing Λ]
  (A B : CochainComplex (ModuleCat.{u} Λ) ℤ) (n : ℤ)
  {C : CochainComplex (ModuleCat.{u} Λ) ℤ}

/-- 式 (16.24a) の二領域の複体を任意に取り、各次数で中項を加群の積に移す。 -/
def prodEquiv : (A ⊞ B).X n ≃ₗ[Λ] A.X n × B.X n where
  toFun z := ((biprod.fst : A ⊞ B ⟶ A).f n z, (biprod.snd : A ⊞ B ⟶ B).f n z)
  invFun p := (biprod.inl : A ⟶ A ⊞ B).f n p.1 + (biprod.inr : B ⟶ A ⊞ B).f n p.2
  map_add' x y := Prod.ext (map_add _ x y) (map_add _ x y)
  map_smul' a x := Prod.ext (map_smul _ a x) (map_smul _ a x)
  left_inv z := ConcreteCategory.congr_hom
    (HomologicalComplex.congr_hom (biprod.total (X := A) (Y := B)) n) z
  right_inv p := by
    apply Prod.ext
    · dsimp only
      rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, biprod_inl_fst_f,
        biprod_inr_fst_f, ModuleCat.id_apply]
      exact add_zero _
    · dsimp only
      rw [map_add, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, biprod_inl_snd_f,
        biprod_inr_snd_f, ModuleCat.id_apply]
      exact zero_add _

/-- 式 (16.24a) の中項の任意の元で、`prodEquiv` の成分は直和の射影である。 -/
theorem prodEquiv_apply (z : (A ⊞ B).X n) :
    prodEquiv A B n z =
      ((biprod.fst : A ⊞ B ⟶ A).f n z, (biprod.snd : A ⊞ B ⟶ B).f n z) :=
  rfl

/-- 式 (16.24a) の包含用の `prodEquiv` の公式。和からの二つの制限を任意の射に一般化する。 -/
theorem prodEquiv_lift (f : C ⟶ A) (g : C ⟶ B) (z : C.X n) :
    prodEquiv A B n ((biprod.lift f g).f n z) = (f.f n z, g.f n z) := by
  rw [prodEquiv_apply, ← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
    biprod_lift_fst_f, biprod_lift_snd_f]

/-- 式 (16.24a) の差制限用の `prodEquiv` の公式。交差への二つの制限を任意の射に一般化する。 -/
theorem desc_prodEquiv (f : A ⟶ C) (g : B ⟶ C) (z : (A ⊞ B).X n) :
    (biprod.desc f (-g)).f n z =
      f.f n (prodEquiv A B n z).1 - g.f n (prodEquiv A B n z).2 := by
  rw [prodEquiv_apply, biprod.desc_eq, sub_eq_add_neg]
  rfl

end SHIGURE.Diagnostic.Gluing
