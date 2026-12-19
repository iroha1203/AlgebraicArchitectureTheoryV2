import Formal.SHIGURE.Part5.Transport.MateFreeRestrict
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# 例15.2a　係数拡大した結合代数の普遍性

## Implementation notes

S と代数の像が可換であることをスカラーの中心性から得る。代数そのものに可換性を要求しない。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a。係数環と結合代数のテンソル積を S 代数と見る。 -/
abbrev base (A : AlgCat.{u} R) : AlgCat.{u} S :=
  letI := b.toAlgebra
  AlgCat.of S (S ⊗[R] A)

/-- 例15.2a。代数射に係数を作用させて延長する。 -/
def prolong {A : AlgCat.{u} R} {B : AlgCat.{u} S} (f : A ⟶ (restrict b).obj B) :
    base b A ⟶ B :=
  letI := b.toAlgebra
  letI := Algebra.compHom B b
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  AlgCat.ofHom (Algebra.TensorProduct.lift (Algebra.ofId S B) (show A →ₐ[R] B from f.hom)
    fun s x => Algebra.commutes s (show B from f x))

/-- 例15.2a。係数 1 を付けて元の代数射に戻す。 -/
def specialize {A : AlgCat.{u} R} {B : AlgCat.{u} S} (g : base b A ⟶ B) :
    A ⟶ (restrict b).obj B :=
  letI := b.toAlgebra
  letI := Algebra.compHom B b
  letI : IsScalarTower R S B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let h : (S ⊗[R] A) →ₐ[S] B := g.hom
  AlgCat.ofHom ((h.restrictScalars R).comp Algebra.TensorProduct.includeRight)

/-- 例15.2a。延長の純テンソルでの値。 -/
theorem prolong_apply {A : AlgCat.{u} R} {B : AlgCat.{u} S} (f : A ⟶ (restrict b).obj B)
    (s : S) (x : A) :
    letI := b.toAlgebra
    prolong b f (s ⊗ₜ[R] x) = s • (show B from f x) := by
  letI := b.toAlgebra
  exact (Algebra.smul_def s (show B from f x)).symm

/-- 例15.2a。制限の元ごとの値。 -/
theorem specialize_apply {A : AlgCat.{u} R} {B : AlgCat.{u} S} (g : base b A ⟶ B) (x : A) :
    letI := b.toAlgebra
    specialize b g x = g ((1 : S) ⊗ₜ[R] x) := rfl

end SHIGURE.Transport.Beck.Free
