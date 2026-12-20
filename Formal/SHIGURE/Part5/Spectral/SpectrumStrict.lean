import Formal.SHIGURE.Part5.Spectral.SpectrumRefinement
import Formal.SHIGURE.Part5.Geometry.EtalePointTest
import Formal.SHIGURE.Part5.Geometry.ScalarChartMap

/-!
# 補題D.6　冪等元を表す近傍から厳密局所環への写像

## Implementation notes

パラメータ環の同じ元を、基本開集合による切断と厳密局所環への写像の両方に使う。
近傍を任意に選んで指定点での評価だけを合わせると、切断を作る射と芽を作る
係数準同型の対応が残るため、後者を前者の大域切断への作用で指定する。
-/

open CategoryTheory AlgebraicGeometry CommRingCat SHIGURE.FiniteRoot
open SHIGURE.Diagnostic
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ B)
  {D : Type u} [CommRing D] [Algebra Γ(B, ⊤) D] {V : B.Etale}

/-- 補題D.6 の細分で基底への制限を元の構造射から計算する。 -/
theorem res_whole (j : V ⟶ whole B) : res j = (overBase V).hom.appTop.hom := by
  have h := Over.w ((Scheme.Etale.forget B).map j)
  change ((Scheme.Etale.forget B).map j).left ≫ 𝟙 B = (overBase V).hom at h
  have w : (show (overBase V).left ⟶ B from ((Scheme.Etale.forget B).map j).left) = (overBase V).hom :=
    (Category.comp_id _).symm.trans h
  exact congrArg (fun g : (overBase V).left ⟶ B => g.appTop.hom) w

variable [IsSepClosed Ω]

/-- 補題D.6 のパラメータ環から厳密局所環への射。幾何点を保つ近傍上の射を使う。 -/
def parameterGerm (y : (lifts x).obj V) (r : (overBase V).left ⟶ Spec (.of D)) :
    D →+* strictRing x :=
  (sectionGerm x y).comp ((Scheme.ΓSpecIso (.of D)).inv ≫ r.appTop).hom

omit [Algebra Γ(B, ⊤) D] in
/-- 補題D.6 のパラメータを近傍の関数に移してから芽を取る計算則。 -/
theorem parameterGerm_apply (y : (lifts x).obj V) (r : (overBase V).left ⟶ Spec (.of D))
    (d : D) : parameterGerm x y r d =
      sectionGerm x y (((Scheme.ΓSpecIso (.of D)).inv ≫ r.appTop).hom d) := rfl

/-- 補題D.6 の指定した解を通る細分。解スキームの étale 性は
`exists_etale_lift`、指定した点の条件はその分類射から得る。 -/
theorem strict_chart [Algebra.Etale Γ(B, ⊤) D] (f : D →+* Ω)
    (hf : f.comp (algebraMap Γ(B, ⊤) D) = Scalar.toChartMap x) :
    ∃ (V : B.Etale) (y : (lifts x).obj V) (r : (overBase V).left ⟶ Spec (.of D)),
      r ≫ Spec.map (ofHom (algebraMap Γ(B, ⊤) D)) = (overBase V).hom ≫ B.toSpecΓ ∧
      arrow x y ≫ r = Spec.map (ofHom f) ∧
      (parameterGerm x y r).comp (algebraMap Γ(B, ⊤) D) = sectionGerm x (wholeLift x) ∧
      (toField x).comp (parameterGerm x y r) = f := by
  letI : Algebra (functions (whole B)) D := inferInstanceAs (Algebra Γ(B, ⊤) D)
  letI : Algebra.Etale (functions (whole B)) D := inferInstanceAs (Algebra.Etale Γ(B, ⊤) D)
  obtain ⟨V,j,y,k,hj,hk,hf'⟩ := exists_refinement x (wholeLift x) D f hf
  obtain ⟨r,hr,hy,he⟩ := parameter_chart x y D f k (hk.trans (res_whole j)) hf'
  refine ⟨V,y,r,hr,hy,?_,?_⟩
  · unfold parameterGerm
    rw [he, RingHom.comp_assoc]
    change (sectionGerm x y).comp (k.comp (algebraMap (functions (whole B)) D)) = _
    rw [hk]
    ext1 a
    rw [RingHom.comp_apply, sectionGerm_res, hj]
  · unfold parameterGerm
    rw [he, ← RingHom.comp_assoc, show (toField x).comp (sectionGerm x y) = evaluate x y
      from RingHom.ext (toField_sectionGerm x y), hf']

end SHIGURE.SmallEtale
