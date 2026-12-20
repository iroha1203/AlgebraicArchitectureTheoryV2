import Formal.SHIGURE.Part5.Spectral.InvariantOrbit
import Formal.SHIGURE.Part2.Quotient.RankOneEquationExamples

/-!
# 定理D.8・16.32　正則 torsor が識別する二つの値

## Implementation notes

作用を自明に固定し、Spec ℤ の二つのコピーの直和への各成分の包含を取る。
正則 torsor の単位切断で読み出しを復元できるため、二つの値の混同を検出できる。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry
open CartesianMonoidalCategory
open scoped MonoidalCategory
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : Over S} (a : RightSchemeAction G X)
  {Z T : Scheme.{u}} (h : X.left ⟶ Z)

open SHIGURE.RealizationFamilies.Quotient SHIGURE.RealizationFamilies.Quotient.Examples

/-- 定理D.8 の正則 torsor の射影は切断を持ち、そこへの引き戻しは射を区別する。 -/
theorem regular_cancel (G : Grp (Over S)) (b : T ⟶ S) {f g : T ⟶ Z}
    (e : (regularRightTorsor G b).total.hom ≫ f = (regularRightTorsor G b).total.hom ≫ g) :
    f = g := by
  have w : (regularUnitSection G b).left ≫ (regularRightTorsor G b).total.hom = 𝟙 T :=
    (MonObj.one : 𝟙_ (Over T) ⟶ (groupBaseChange G b).X).w
  simpa only [← Category.assoc, w, Category.id_comp] using
    congrArg (fun p => (regularUnitSection G b).left ≫ p) e

/-- 定理D.8 の固定値域での正負例。定数値を別の成分に移すと降下の等式が破れる。 -/
theorem regular_test :
    let B := Spec (CommRingCat.of ℤ)
    let H := frameGroup (k := ℤ) (sig := squareZeroSignature) (fun _ => 1)
    let Q := regularQuotientObject (pointAction H) (𝟙 (Over.mk (𝟙 B)))
    let u := Spec.map (CommRingCat.ofHom (RingHom.fst ℤ ℤ))
    let v := Spec.map (CommRingCat.ofHom (RingHom.snd ℤ ℤ))
    Q.torsor.total.hom ≫ u = Q.map.left ≫ u ∧ Q.torsor.total.hom ≫ v ≠ Q.map.left ≫ u := by
  intro B H Q u v
  have hu : Q.torsor.total.hom ≫ u = Q.map.left ≫ u := by
    simpa only [Over.id_left, Category.id_comp] using
      regular_value (pointAction H) u rfl (𝟙 (Over.mk (𝟙 B)))
  refine ⟨hu, fun hv => ?_⟩
  have e : u = v := regular_cancel H (𝟙 B) (hu.trans hv.symm)
  have he := congrArg (fun m => m.hom ((1, 0) : ℤ × ℤ)) (Spec.map_injective e)
  exact one_ne_zero (show (1 : ℤ) = 0 from he)

end SHIGURE.Diagnostic.Tests
