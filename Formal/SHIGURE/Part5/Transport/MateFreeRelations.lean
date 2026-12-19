import Formal.SHIGURE.Part5.Transport.MateFreeWords

/-!
# 構成14.6b と例15.2a　テンソル代数の生成元と関係

## Implementation notes

例15.2a では源の加群に原始操作がなく、目標の単位則と結合則は
`FreeAlgebra` で既に成り立つ。したがって構成14.6b の木の商を作り直さず、
加群の台集合を生成元とする自由代数に線形性を課す。
`TensorAlgebra.Rel` の二つの関係から零元の関係も従う。
商の普遍性には `RingQuot.liftAlgHom` を用い、生成元での評価と
`FreeAlgebra.toTensor` への前合成によって `freeHom` との一致を確認する。
-/

open CategoryTheory

universe u

namespace SHIGURE.Transport.Beck.Free

variable {R : Type u} [CommRing R] {M : ModuleCat.{u} R} {A : AlgCat.{u} R}

/-- 構成14.6b の線形性を例15.2a で読むための `TensorAlgebra.Rel` の API 補題。
本文の加群 M の台集合上の自由代数から単位付き結合代数 A への任意の代数射を扱う。 -/
theorem respects_rel_iff (f : FreeAlgebra R M →ₐ[R] A) :
    (∀ ⦃x y⦄, TensorAlgebra.Rel R M x y → f x = f y) ↔
      (∀ x y : M, f (FreeAlgebra.ι R (x + y)) = f (FreeAlgebra.ι R x) + f (FreeAlgebra.ι R y)) ∧
      (∀ (r : R) (x : M), f (FreeAlgebra.ι R (r • x)) = r • f (FreeAlgebra.ι R x)) := by
  constructor
  · intro h
    exact ⟨fun x y => (h .add).trans (map_add f _ _),
      fun r x => (h .smul).trans (map_smul f r (FreeAlgebra.ι R x))⟩
  · rintro ⟨ha, hs⟩ x y h
    cases h with
    | add => exact (ha _ _).trans (map_add f _ _).symm
    | smul => exact (hs _ _).trans (map_smul f _ _).symm

/-- 例15.2a の加群 M と代数 A に対する構成14.6b の Hom 対応。
関係を保つ自由代数射は商を通じて一意に線形写像に対応する。 -/
noncomputable def relationHom (M : ModuleCat.{u} R) (A : AlgCat.{u} R) :
    {f : FreeAlgebra R M →ₐ[R] A // ∀ ⦃x y⦄, TensorAlgebra.Rel R M x y → f x = f y} ≃
      (M ⟶ (underlying R).obj A) :=
  (RingQuot.liftAlgHom R (s := TensorAlgebra.Rel R M) (B := A)).trans
    ((ConcreteCategory.homEquiv (X := tensor M) (Y := A)).symm.trans (freeHom M A))

/-- 構成14.6b の生成元評価を表す `relationHom` の API 補題。
例15.2a で線形性の関係を保つ自由代数射 f と加群元 x は任意。 -/
theorem relationHom_apply
    (f : {g : FreeAlgebra R M →ₐ[R] A // ∀ ⦃x y⦄, TensorAlgebra.Rel R M x y → g x = g y})
    (x : M) : relationHom M A f x = f.val (FreeAlgebra.ι R x) := by
  change (RingQuot.liftAlgHom R f) (TensorAlgebra.ι R x) = _
  rw [← TensorAlgebra.ringQuot_mkAlgHom_freeAlgebra_ι_eq_ι]
  exact RingQuot.liftAlgHom_mkAlgHom_apply R f.val f.property _

/-- 構成14.6b の零元の関係を確認する `relationHom` の API 補題。
例15.2a の自由代数射 f には加法とスカラー倍の関係だけを課す。 -/
theorem relationHom_zero
    (f : {g : FreeAlgebra R M →ₐ[R] A // ∀ ⦃x y⦄, TensorAlgebra.Rel R M x y → g x = g y}) :
    f.val (FreeAlgebra.ι R 0) = 0 := by
  rw [← relationHom_apply]
  exact map_zero (relationHom M A f).hom

/-- 例15.2a の `freeHom` と構成14.6b の対応の一致。
本文のテンソル代数からの任意の代数射 g を生成元に制限し、関係を保つ自由代数射に
戻すと、標準商写像への前合成になる。 -/
theorem relationHom_symm_freeHom (g : tensor M ⟶ A) :
    ((relationHom M A).symm (freeHom M A g)).val = g.hom.comp FreeAlgebra.toTensor := by
  apply FreeAlgebra.hom_ext
  funext x
  rw [Function.comp_apply, ← relationHom_apply, Equiv.apply_symm_apply, Function.comp_apply,
    AlgHom.comp_apply, FreeAlgebra.toTensor_ι]
  rfl

/-- 例15.2a の `alpha` への適用。本文の環射 b と S 加群 X に対し、係数制限した
次数一の挿入に構成14.6b で対応する自由代数射は、商を通じて mate を誘導する。 -/
theorem relationHom_symm_alpha {S : Type u} [CommRing S] (b : R →+* S) (X : ModuleCat.{u} S) :
    ((relationHom ((ModuleCat.restrictScalars b).obj X) ((restrict b).obj (tensor X))).symm
      ((ModuleCat.restrictScalars b).map ((adj S).unit.app X))).val =
        ((alpha b).app X).hom.comp
          (FreeAlgebra.toTensor (R := R) (M := (ModuleCat.restrictScalars b).obj X)) := by
  have h := relationHom_symm_freeHom (M := (ModuleCat.restrictScalars b).obj X)
    (A := (restrict b).obj (tensor X)) ((alpha b).app X)
  rw [alpha_eq_freeHom_symm, Equiv.apply_symm_apply] at h
  rw [alpha_eq_freeHom_symm]
  exact h

end SHIGURE.Transport.Beck.Free
