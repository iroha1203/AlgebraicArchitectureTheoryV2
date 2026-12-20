import Formal.SHIGURE.Part5.Spectral.TestCoverage
import Formal.SHIGURE.Part2.Quotient.RegularQuotientCharts
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# 定理D.8・16.32　商スタックへの滑らかな試験と制限

## Implementation notes

商への試験射の滑らかさは係数基底への射の滑らかさとは異なる。
標準アトラスで引き戻したときの torsor 全空間から係数空間への射を使う。
第6章の実際の商の擬関手を用いるので、試験射間の射には同変構造との整合も含まれる。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)

/-- 定理D.8 の全試験の圏。第6章の商の擬関手の Grothendieck 構成を使う。 -/
abbrev All := CoGrothendieck (quotientPseudofunctor a)

/-- 定理D.8 の試験対象が持つ実際の同変 torsor。 -/
abbrev object (Y : All a) : QuotientObject a Y.base := Y.fiber

/-- 定理D.8 のアトラス上の滑らかさ。試験対象の同変射を判定する。 -/
def smooth : ObjectProperty (All a) := fun Y => Smooth (object a Y).map.left

/-- 定理D.8 の滑らかな試験の圏。充満部分圏を取る条件は対象だけに課す。 -/
abbrev Site := (smooth a).FullSubcategory

/-- 定理D.8 の試験対象の条件は、同変射の基礎スキーム射の滑らかさ。 -/
theorem smooth_iff (Y : All a) : smooth a Y ↔ Smooth (object a Y).map.left := Iff.rfl

/-- 定理D.8 の試験対象の条件は étale 射との前合成で保たれる。
torsor の射影に沿って引き戻した étale 射と、元の滑らかな同変射の合成を使う。 -/
theorem smooth_restrict (Y : Site a) (U : Y.obj.base.Etale) :
    smooth a (CoGrothendieck.domainCartesianLift Y.obj.fiber (overBase U).hom) := by
  let E := object a Y.obj
  let f := (overBase U).hom
  haveI : Etale f := U.prop
  haveI : Smooth E.map.left := (smooth_iff a _).mp Y.property
  change Smooth (pullback.fst E.torsor.total.hom f ≫ E.map.left)
  infer_instance

/-- 定理D.8・16.32 の商スタック上の滑らかな試験射と étale 被覆による位相。 -/
abbrev smoothTopology : GrothendieckTopology (Site a) :=
  topology (P := smooth a) (smooth_restrict a)

end SHIGURE.Diagnostic.Tests
