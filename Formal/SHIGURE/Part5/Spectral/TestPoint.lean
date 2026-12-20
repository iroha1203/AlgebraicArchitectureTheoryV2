import Formal.SHIGURE.Part5.Spectral.TestSmooth
import Formal.SHIGURE.Part5.Geometry.PlanePoints
import Formal.SHIGURE.Part2.Quotient.RankOneEquationExamples
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# 定理D.8・16.32　点への作用による試験射の判定

## Implementation notes

同じ商スタックに対し、係数基底自身と平面の原点を比較する。後者の像は
開でないため、全射な torsor 射影との合成も滑らかにはなれない。
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry Opposite
open SHIGURE.StackGeometry SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Tests

variable {S : Scheme.{u}} (G : Grp (Over S))

open SHIGURE.RealizationFamilies.Quotient SHIGURE.RealizationFamilies.Quotient.Examples

/-- 定理D.8 の自明な作用に対し、基底射から正則 torsor で作った試験対象。 -/
def pointTest {T : Scheme.{u}} (f : T ⟶ S) : All (pointAction G) :=
  ⟨T, regularQuotientObject (pointAction G) (Over.homMk f (by simp) : Over.mk f ⟶ _)⟩

/-- 定理D.8 の自明な作用では同変射は torsor 射影と基底射の合成。 -/
theorem pointTest_iff {T : Scheme.{u}} (f : T ⟶ S) :
    smooth (pointAction G) (pointTest G f) ↔ Smooth (pullback.snd G.X.hom f ≫ f) := by
  rw [smooth_iff]
  have e := (object (pointAction G) (pointTest G f)).map.w
  change _ ≫ 𝟙 S = pullback.snd G.X.hom f ≫ f at e
  rw [Category.comp_id, Functor.id_map] at e
  rw [e]

/-- 定理D.8 の肯定例。第6章のフレーム群の滑らかさを使う場合。 -/
theorem smooth_identity [Smooth G.X.hom] :
    smooth (pointAction G) (pointTest G (𝟙 S)) := by
  rw [pointTest_iff]
  infer_instance

/-- 定理D.8 の否定例。真の一般化を持つ点への制限は開写像にならない。 -/
theorem not_smooth_point (x y : S) (h : y ⤳ x) (hne : y ≠ x) :
    ¬ smooth (pointAction G) (pointTest G (S.fromSpecResidueField x)) := by
  rw [pointTest_iff]
  intro hs
  let f := S.fromSpecResidueField x
  haveI : Surjective (pullback.snd G.X.hom f) := (regularRightTorsor G f).surjective_projection
  have ho := (pullback.snd G.X.hom f ≫ f).isOpenMap.isOpen_range
  have e : Set.range ⇑(pullback.snd G.X.hom f ≫ f) = {x} :=
    ((pullback.snd G.X.hom f).surjective.range_comp f).trans
      (S.range_fromSpecResidueField x)
  rw [e] at ho
  exact hne (h.mem_open ho rfl)

/-- 定理D.8 の平面上の一階フレーム群に対する二つの試験射。 -/
theorem point_test :
    let H := frameGroup (k := Plane.Coord) (sig := squareZeroSignature) (fun _ => 1)
    let B := Spec (CommRingCat.of Plane.Coord)
    smooth (pointAction H) (pointTest H (𝟙 B)) ∧
      ¬ smooth (pointAction H) (pointTest H (B.fromSpecResidueField Plane.origin)) := by
  intro H B
  haveI : Smooth H.X.hom := frameGroup_smooth _
  refine ⟨smooth_identity H, not_smooth_point H Plane.origin Plane.generic Plane.specializes ?_⟩
  intro e
  have h := congrArg Plane.beta e
  rw [Plane.beta_generic, Plane.beta_origin] at h
  contradiction

end SHIGURE.Diagnostic.Tests
