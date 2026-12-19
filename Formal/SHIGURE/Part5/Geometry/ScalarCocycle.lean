import Formal.SHIGURE.Part5.Geometry.ScalarOverlap
import Formal.SHIGURE.Part5.Geometry.ScalarGlobal

/-!
# 構成16.8・D.7　重なり上の標準比較のコサイクル

## Implementation notes

二つのチャートの比較には、一つの試験スキーム上の同じ読み出しに向かう二つの
基底変更同型を使う。三本の射が同じ基底への射を与える任意の試験スキームで
比較できるようにすることで、三重のファイバー積の括弧には依存しない。
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CommRingCat Polynomial Opposite
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u v
namespace SHIGURE.Diagnostic.Scalar

open RootFamily
attribute [local instance] hasSheafifyModule
variable {T : Scheme.{u}} {L S : Type u} {I : Type v} [Finite S]
  {R : I → CommRingCat.{u}} (g : ∀ i, T ⟶ Spec (R i)) (a : ∀ i, L → S → R i)
  (c : L → S → Γ(T, ⊤)) (e : ∀ i l s, overlapMap (g i) (a i l s) = c l s)
  (Λ : Type u) [Ring Λ]

/-- 付録D.2 の二つのチャートの根の層の比較。支持の制限と同時に比較する。 -/
def compareSystems (l : L) (i j : I) :
    system (𝟙 (Spec (R i))) (product (linear (a i))) (product_dvd (linear (a i))) Λ l ⋙
      inverse (g i) Λ ≅
    system (𝟙 (Spec (R j))) (product (linear (a j))) (product_dvd (linear (a j))) Λ l ⋙
      inverse (g j) Λ :=
  overlapSystem (g i) (a i) c (e i) Λ l ≪≫ (overlapSystem (g j) (a j) c (e j) Λ l).symm

/-- 付録D.2 の根の層の比較は同じ読み出しへの標準比較を保つ。 -/
theorem compareSystems_overlap (l : L) (i j : I) :
    compareSystems g a c e Λ l i j ≪≫ overlapSystem (g j) (a j) c (e j) Λ l =
      overlapSystem (g i) (a i) c (e i) Λ l := by
  simp [compareSystems]

/-- 付録D.2 の三重の重なりでの根の層のコサイクル条件。 -/
theorem compareSystems_cocycle (l : L) (i j k : I) :
    compareSystems g a c e Λ l i j ≪≫ compareSystems g a c e Λ l j k =
      compareSystems g a c e Λ l i k := by
  simp [compareSystems]

variable [Finite L] {K : Cells.{u}} (U : Support K S) (h : U.FaceMono)

/-- 付録D.2 の複体の比較。根の層の比較と同じ基底変更で構成する。 -/
def compareComplexes (i j : I) :
    ((inverse (g i) Λ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (scalarComplex (𝟙 (Spec (R i))) (a i) Λ U h) ≅
    ((inverse (g j) Λ).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (scalarComplex (𝟙 (Spec (R j))) (a j) Λ U h) :=
  overlapComplex (g i) (a i) c (e i) Λ U h ≪≫ (overlapComplex (g j) (a j) c (e j) Λ U h).symm

/-- 付録D.2 の複体の比較は同じ読み出しへの標準比較を保つ。 -/
theorem compareComplexes_overlap (i j : I) :
    compareComplexes g a c e Λ U h i j ≪≫ overlapComplex (g j) (a j) c (e j) Λ U h =
      overlapComplex (g i) (a i) c (e i) Λ U h := by
  simp [compareComplexes]

/-- 付録D.2 の三重の重なりでの診断複体のコサイクル条件。 -/
theorem compareComplexes_cocycle (i j k : I) :
    compareComplexes g a c e Λ U h i j ≪≫ compareComplexes g a c e Λ U h j k =
      compareComplexes g a c e Λ U h i k := by
  simp [compareComplexes]

end SHIGURE.Diagnostic.Scalar
