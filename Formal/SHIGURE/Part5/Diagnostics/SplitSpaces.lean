import Formal.SHIGURE.Part5.Diagnostics.SplitHomology
import Formal.SHIGURE.Part5.Diagnostics.SplitBiprod
import Formal.SHIGURE.Part5.Diagnostics.SplitKernel

/-!
# 定理16.25　二行の短完全列の成分表示

## Implementation notes

各領域の単一ラベル射影を二領域の直和でまとめ、差制限の核と余核に下ろす。射影の全単射性を使うので、自然な分裂を持たない短完全列に切断を入れる必要がない。
-/

open CategoryTheory
universe u v w i r
noncomputable section
namespace SHIGURE.Diagnostic.Gluing
variable {K M N : Cells.{u}} {T : Type v} {U : Type w} {I : Type i}
open HomologicalComplex Global Defect CategoryTheory.Limits
namespace Area
variable (P : Area K T I) (k : Type r) [Field k] (A B : Set T)

/-- 定理16.25 の二領域の直和を有限ラベル族の成分に分ける。 -/
theorem localSelect_bijective [Finite I] (n : ℤ) :
    Function.Bijective (LinearMap.pi fun l => (P.localSelect k A B n l).hom) :=
  biprod_pi_bijective _ _ ((P.part A).coord_bijective k n) ((P.part B).coord_bijective k n)

/-- 定理16.25 の差制限をラベル成分で計算する。 -/
theorem coord_diff (n : ℤ) (l : I)
    (x : (((P.part A).complex k).homology n ⊞ ((P.part B).complex k).homology n :
      ModuleCat.{max i u r} k)) :
    (P.meet A B).coord k n l ((P.toMeet k A B n).hom x) =
      ((P.single l).toMeet k A B n).hom ((P.localSelect k A B n l).hom x) :=
  ConcreteCategory.congr_hom (P.toMeet_select k A B n l) x

/-- 定理16.25 の Q の成分射影。 -/
abbrev qCoord (l : I) := quotMap _ _ _ _ (P.coord_diff k A B 0 l)

/-- 定理16.25 の P の成分射影。 -/
abbrev pCoord (l : I) := kerMap _ _ _ _ (P.coord_diff k A B 1 l)

/-- 定理16.25 の有限ラベル族で Q は成分の余核の直和。 -/
theorem qCoord_bijective [Finite I] :
    Function.Bijective (LinearMap.pi (P.qCoord k A B)) :=
  quotMap_pi_bijective _ _ _ _ (P.coord_diff k A B 0)
    (P.localSelect_bijective k A B 0) ((P.meet A B).coord_bijective k 0)

/-- 定理16.25 の有限ラベル族で P は成分の核の直和。 -/
theorem pCoord_bijective [Finite I] :
    Function.Bijective (LinearMap.pi (P.pCoord k A B)) :=
  kerMap_pi_bijective _ _ _ _ (P.coord_diff k A B 1)
    (P.localSelect_bijective k A B 1) ((P.meet A B).coord_bijective k 1)

/-- 定理16.25 の j は連結射の自然性により成分射影と可換。 -/
theorem coord_j (l : I) (z : P.QSpace k A B) :
    (P.part (A ∪ B)).coord k 1 l (P.j k A B z) =
      (P.single l).j k A B (P.qCoord k A B l z) := by
  induction z using Submodule.Quotient.induction_on with
  | _ x => exact ConcreteCategory.congr_hom (P.delta_select k A B 0 l) x

/-- 定理16.25 の t は二領域への制限の自然性により成分射影と可換。 -/
theorem coord_t (l : I) (x : ((P.part (A ∪ B)).complex k).homology 1) :
    P.pCoord k A B l (P.t k A B x) =
      (P.single l).t k A B ((P.part (A ∪ B)).coord k 1 l x) :=
  Subtype.ext (ConcreteCategory.congr_hom (P.toLocal_select k A B 1 l) x)

end Area

end SHIGURE.Diagnostic.Gluing
