import Formal.SHIGURE.Part5.Transport.MateFreeGenerator

/-!
# 例15.2a　自由代数への延長と混合比較の純テンソル上の値

## Implementation notes

次数 n の純テンソルを、次数一の挿入 `TensorAlgebra.ι` の像の順序付き積で表す。
単位付き結合代数には可換性を仮定しないため、有限集合上の積は使わず、
`List.ofFn` と `List.prod` で因子の順序を保つ。空積も同じ式で扱う。
`freeHom` の逆写像で延長を取り、定理15.2 の mate とこの延長を生成元上で照合する。
-/

open CategoryTheory

universe u

namespace SHIGURE.Transport.Beck.Free

variable {R S : Type u} [CommRing R] [CommRing S]
variable {M : ModuleCat.{u} R} {A : AlgCat.{u} R}

/-- 例15.2a の `freeHom` の API 補題。本文の任意の線形写像 f と代数射 g について、
生成元上で f に一致することが g を一意に特徴づける。 -/
theorem eq_freeHom_symm_iff (g : tensor M ⟶ A) (f : M ⟶ (underlying R).obj A) :
    g = (freeHom M A).symm f ↔ ∀ x : M, g (TensorAlgebra.ι R x) = f x := by
  rw [← (freeHom M A).apply_eq_iff_eq, Equiv.apply_symm_apply]
  exact ⟨fun h x => DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) x,
    fun h => ModuleCat.hom_ext (LinearMap.ext h)⟩

/-- 例15.2a の `freeHom` の API 補題。本文の任意の線形写像 f と n 個の加群元 x に対し、
一意な延長は純テンソルを f の像の積に送る。 -/
theorem freeHom_symm_prod_ι (f : M ⟶ (underlying R).obj A) {n : ℕ} (x : Fin n → M) :
    (freeHom M A).symm f (List.ofFn fun i => TensorAlgebra.ι R (x i)).prod =
      (List.ofFn fun i => (show A from f (x i))).prod := by
  change TensorAlgebra.lift R (A := A) f.hom _ = _
  rw [map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, TensorAlgebra.lift_ι_apply]
  rfl

variable (b : R →+* S) (X : ModuleCat.{u} S)

/-- 例15.2a の `alpha` の API 補題。本文の環射 b と S 加群 X について、
mate は次数一への挿入を b に沿って係数制限した線形写像の一意な延長である。 -/
theorem alpha_eq_freeHom_symm :
    (alpha b).app X =
      (freeHom ((ModuleCat.restrictScalars b).obj X) ((restrict b).obj (tensor X))).symm
        ((ModuleCat.restrictScalars b).map ((adj S).unit.app X)) :=
  (eq_freeHom_symm_iff _ _).2 (alpha_generator b X)

/-- 例15.2a の純テンソルの公式。本文の環射 b、S 加群 X と任意の n 個の元 x に対し、
定理15.2 で生成した mate が同じ順序の純テンソルを与える。 -/
theorem alpha_prod_ι {n : ℕ} (x : Fin n → X) :
    (alpha b).app X
      (List.ofFn fun i => TensorAlgebra.ι R (M := (ModuleCat.restrictScalars b).obj X) (x i)).prod =
      (List.ofFn fun i => TensorAlgebra.ι S (x i)).prod := by
  rw [alpha_eq_freeHom_symm]
  exact freeHom_symm_prod_ι (A := (restrict b).obj (tensor X))
    ((ModuleCat.restrictScalars b).map ((adj S).unit.app X)) x

end SHIGURE.Transport.Beck.Free
