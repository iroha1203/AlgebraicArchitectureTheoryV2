import Formal.SHIGURE.Part5.Geometry.BettiFree
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# 補題D.4　切断上の微分行列と茎での行列

## Implementation notes

補題D.4 の有限階数自由表示を取った近傍を `X` とする。小行列式の零点を
近傍全体で比較するため、大域切断と各点の茎に同じ自由表示から基底を入れる。
点ごとに独立に基底を選ぶと、行列の成分が共通の切断から来ることを保証できない。
-/

open CategoryTheory AlgebraicGeometry Opposite SHIGURE.SchemeDescent
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Betti

variable {X : Scheme.{u}} {M N : X.Modules} {n m : ℕ}

/-- 補題D.4 の局所自由表示 `e` による切断の基底。第2部の切断の座標を用いる。 -/
def sectionBasis
    (e : M ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules)) :
    Module.Basis (Fin n) Γ(X, ⊤) Γ(M, ⊤) :=
  let E : X.Modules ⥤ ModuleCat Γ(X, ⊤) := SheafOfModules.evaluation X.ringCatSheaf (op ⊤)
  Module.Basis.ofEquivFun (((E.mapIso e).toLinearEquiv).trans
    (freeModuleSheafSectionsEquiv X ⊤ n))

/-- 補題D.4 の局所自由表示 `e` を任意の点 `x` の茎に移して得る局所環上の基底。 -/
def stalkBasis (x : X)
    (e : M ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules)) :
    Module.Basis (Fin n) (X.presheaf.stalk x) ((moduleStalk x).obj M) :=
  Module.Basis.ofEquivFun (((moduleStalk x).mapIso e).toLinearEquiv.trans (freeStalkEquiv x n))

/-- 補題D.4 の `stalkBasis` の座標 API。同一の自由表示に対し、任意の大域切断の
芽の座標を `freeStalkEquiv_germ` によって計算する。 -/
theorem stalkBasis_repr_germ (x : X)
    (e : M ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules))
    (s : Γ(M, ⊤)) (i : Fin n) :
    (stalkBasis x e).repr (M.presheaf.germ ⊤ x trivial s) i =
      (X.presheaf.Γgerm x).hom ((sectionBasis e).repr s i) := by
  rw [stalkBasis, Module.Basis.ofEquivFun_repr_apply, sectionBasis, Module.Basis.ofEquivFun_repr_apply]
  change freeStalkEquiv x n ((moduleStalk x).map e.hom (M.presheaf.germ ⊤ x trivial s)) i = _
  rw [moduleStalk_map_germ]
  exact freeStalkEquiv_germ x n ⊤ trivial (e.hom.app ⊤ s) i

/-- 補題D.4 の `stalkBasis` の基底ベクトルは同じ自由表示の基底切断の芽である。 -/
theorem stalkBasis_apply (x : X)
    (e : M ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules))
    (j : Fin n) :
    stalkBasis x e j = M.presheaf.germ ⊤ x trivial (sectionBasis e j) := by
  apply (stalkBasis x e).repr.injective
  ext i
  rw [stalkBasis_repr_germ, Module.Basis.repr_self, Module.Basis.repr_self,
    Finsupp.single_apply, Finsupp.single_apply]
  split
  · exact (map_one _).symm
  · exact (map_zero _).symm

/-- 補題D.4 の三項の各微分 `d` を、隣接する項の自由表示 `e` と `f` により
近傍全体の切断に係数を持つ行列にする。 -/
def sectionMatrix
    (e : M ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules))
    (f : N ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m)) : X.Modules))
    (d : M ⟶ N) : Matrix (Fin m) (Fin n) Γ(X, ⊤) :=
  LinearMap.toMatrix (sectionBasis e) (sectionBasis f) (d.val.app (op ⊤)).hom

/-- 補題D.4 の微分の行列を比較する API。隣接する項の有限自由表示を固定すると、
任意の点で微分の茎の行列は `sectionMatrix` の各成分の芽から得られる。 -/
theorem stalkBasis_matrix (x : X)
    (e : M ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin n)) : X.Modules))
    (f : N ≅ (SheafOfModules.free (R := X.ringCatSheaf) (ULift.{u} (Fin m)) : X.Modules))
    (d : M ⟶ N) :
    LinearMap.toMatrix (stalkBasis x e) (stalkBasis x f) ((moduleStalk x).map d).hom =
      (sectionMatrix e f d).map (X.presheaf.Γgerm x).hom := by
  ext i j
  rw [LinearMap.toMatrix_apply, stalkBasis_apply, Matrix.map_apply, sectionMatrix,
    LinearMap.toMatrix_apply]
  change (stalkBasis x f).repr ((moduleStalk x).map d
    (M.presheaf.germ ⊤ x trivial (sectionBasis e j))) i = _
  rw [moduleStalk_map_germ]
  exact stalkBasis_repr_germ x f (d.app ⊤ (sectionBasis e j)) i

end SHIGURE.Diagnostic.Betti
