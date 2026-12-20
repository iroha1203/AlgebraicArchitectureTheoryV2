import Formal.SHIGURE.Part6.ObservationSufficiency.LawSupport.Families
import Formal.SHIGURE.Part5.Diagnostics.FamilyMap
import Formal.SHIGURE.Part5.Diagnostics.SplitKernel

/-!
# 定理20.13　比較の一次コホモロジーとラベル成分

## Implementation notes

定理16.25 の核・余核の積分解に、定義16.1 の閉元から構成した座標を渡す。
一つの成分の同型性を全体の次元だけから推定せず、射影との可換性を
すべての代表について調べる。
-/

namespace SHIGURE.LawSupport

open CategoryTheory Diagnostic HomologicalComplex
universe i u r
noncomputable section
variable {I : Type i} (K : I → Cells.{u}) (k : Type r) [Field k]

/-- 定理20.13 の各ラベルの一次コホモロジーへの射影。 -/
def coordinate (l : I) :
    (Family.complex K k).homology 1 →ₗ[k] ((K l).cochains k).homology 1 :=
  (LinearMap.proj l).comp (h1Equiv K k).toLinearMap

/-- 定理20.13 の成分射影の組は全単射。 -/
theorem coordinates_bijective : Function.Bijective (LinearMap.pi (coordinate K k)) :=
  (h1Equiv K k).bijective

variable {K k} {N : I → Cells.{u}} (φ : ∀ l, (K l).short k ⟶ (N l).short k)

/-- 定理20.13 の成分ごとの比較は全体の比較を一次に移した後も射影と可換。 -/
theorem coordinate_map (l : I) (x : (Family.complex K k).homology 1) :
    coordinate N k l ((homologyMap (Family.map φ) 1).hom x) =
      (homologyMap (Three.map (φ l)) 1).hom (coordinate K k l x) := by
  obtain ⟨z, rfl⟩ := classOf_surjective _ 1 x
  change h1Equiv N k (homologyMap (Family.map φ) 1 (classOf _ 1 z)) l =
    homologyMap (Three.map (φ l)) 1 (h1Equiv K k (classOf _ 1 z) l)
  rw [homologyMap_classOf, h1Equiv_classOf, h1Equiv_classOf]
  refine Eq.trans ?_ (homologyMap_classOf (Three.map (φ l)) 1 (projectCycle K k l z)).symm
  apply congrArg (classOf _ 1)
  apply Subtype.ext
  rw [projectCycle_val, mapCocycle_val, mapCocycle_val, projectCycle_val]
  rfl

/-- 定理20.13 の全体の一次比較の全単射性は各ラベルでの同じ条件と同値。 -/
theorem blocks_iff :
    Function.Bijective (homologyMap (Family.map φ) 1).hom ↔
      ∀ l, Function.Bijective (homologyMap (Three.map (φ l)) 1).hom :=
  Gluing.Global.bijective_iff_pi _ _ (coordinate K k) (coordinate N k)
    (coordinate_map φ) (coordinates_bijective K k) (coordinates_bijective N k)

/-- 定理20.13 の各ラベルの比較が同型なら、全体の一次比較も同型。逆も成立する。 -/
theorem blocks_isIso_iff :
    IsIso (homologyMap (Family.map φ) 1) ↔
      ∀ l, IsIso (homologyMap (Three.map (φ l)) 1) := by
  simp only [ConcreteCategory.isIso_iff_bijective]
  exact blocks_iff φ

end
end SHIGURE.LawSupport
