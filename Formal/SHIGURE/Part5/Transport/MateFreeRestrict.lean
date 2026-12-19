import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# 例15.2a　単位的結合代数の係数制限

## Implementation notes

環射でスカラー作用を引き戻す。両経路とも台加群の作用は同じ環射との合成になる。
-/

open CategoryTheory
open scoped TensorProduct
universe u
noncomputable section
namespace SHIGURE.Transport.Beck.Free
variable {R S : Type u} [CommRing R] [CommRing S] (b : R →+* S)

/-- 例15.2a。環射による代数の係数制限。 -/
abbrev restrictObj (A : AlgCat.{u} S) : AlgCat.{u} R :=
  letI := Algebra.compHom A b
  AlgCat.of R A

/-- 例15.2a。元の代数射を係数制限の後でも使う。 -/
def restrictMap {A B : AlgCat.{u} S} (f : A ⟶ B) : restrictObj b A ⟶ restrictObj b B :=
  letI := Algebra.compHom A b
  letI := Algebra.compHom B b
  AlgCat.ofHom {
    toRingHom := f.hom.toRingHom
    commutes' := fun r => f.hom.commutes (b r) }

/-- 例15.2a。単位的結合代数の制限関手。 -/
def restrict : AlgCat.{u} S ⥤ AlgCat.{u} R where
  obj := restrictObj b
  map := restrictMap b
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 例15.2a。二つの理論を結ぶ解釈と係数制限の交換。 -/
theorem square :
    restrict b ⋙ forget₂ (AlgCat R) (ModuleCat R) = forget₂ (AlgCat S) (ModuleCat S) ⋙
      ModuleCat.restrictScalars b := rfl

end SHIGURE.Transport.Beck.Free
