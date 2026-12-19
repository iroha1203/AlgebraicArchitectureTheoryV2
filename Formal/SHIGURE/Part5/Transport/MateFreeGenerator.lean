import Formal.SHIGURE.Part5.Transport.MateFreeSquare

/-!
# 例15.2a　混合比較と生成元

## Implementation notes

標準比較が合成随伴の単位を保つ等式を用いる。両側の制限は台加群上で同じ作用を与えるので、単位の像を同じ台集合で計算できる。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a の順方向の同型は、係数 1 と次数一への挿入を交換する。 -/
theorem sigma_generator (M : ModuleCat.{u} R) (x : M) :
    letI := b.toAlgebra
    (sigma b).hom.app M ((1 : S) ⊗ₜ[R] TensorAlgebra.ι R x) =
      TensorAlgebra.ι S (M := (ModuleCat.extendScalars b).obj M)
        ((ModuleCat.extendRestrictScalarsAdj b).unit.app M x) := by
  letI := b.toAlgebra
  have e := Multilinear.Mixed.canonical_unit ((adj R).comp (changeAdj b))
    ((ModuleCat.extendRestrictScalarsAdj b).comp (adj S)) (square b) M
  rw [Adjunction.comp_unit_app, Adjunction.comp_unit_app] at e
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) x

/-- 例15.2a の自由関手が生成元を写す式。 -/
theorem map_generator {M N : ModuleCat.{u} R} (f : M ⟶ N) (x : M) :
    (extend R).map f (TensorAlgebra.ι R x) = TensorAlgebra.ι R (f x) := by
  exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((adj R).unit.naturality f)) x).symm

/-- 例15.2a の生成比較は次数一の元をそのまま送る。 -/
theorem alpha_generator (X : ModuleCat.{u} S) (x : X) :
    (alpha b).app X (TensorAlgebra.ι R (M := (ModuleCat.restrictScalars b).obj X) x) =
      TensorAlgebra.ι S x := by
  letI := b.toAlgebra
  let p := ModuleCat.extendRestrictScalarsAdj.{u,u,u} b
  let M := (ModuleCat.restrictScalars b).obj X
  rw [alpha_app]
  change (extend S).map (p.counit.app X)
    ((sigma b).hom.app M ((1 : S) ⊗ₜ[R] TensorAlgebra.ι R (M := M) x)) = _
  rw [sigma_generator]
  refine (map_generator (p.counit.app X) (p.unit.app M x)).trans ?_
  exact congrArg (TensorAlgebra.ι S (M := X))
    (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (p.right_triangle_components X)) x)

end SHIGURE.Transport.Beck.Free
