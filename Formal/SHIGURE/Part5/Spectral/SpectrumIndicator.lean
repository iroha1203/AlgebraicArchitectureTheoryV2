import Formal.SHIGURE.Part5.Spectral.SpectrumLift
import Formal.SHIGURE.Part5.Spectral.SpectrumRead

/-!
# 補題D.6　厳密局所環での一意持ち上げによる茎同型の逆写像

## Implementation notes

一つの根の基本開集合を与える冪等元を選び、分類環の同じ元を使って
厳密局所環での一意性と茎の値を結ぶ。根全体を一つの近傍で番号付けすると
重根をもつ場合に適用できないため、各根の開閉集合を別々の近傍で実現する。
-/

open CategoryTheory AlgebraicGeometry CommRingCat
open SHIGURE.FiniteRoot SHIGURE.SmallEtale
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ B) {P : Polynomial Γ(B, ⊤)} (Λ : Type u) [Ring Λ]

/-- 補題D.6 の茎同型の逆写像を各根の指示関数で計算する。
本文のモニック性と幾何点だけから、冪等元の方程式の étale な解空間と
近傍を得る。同じ解の芽が厳密局所環での一意解であり、その基本開集合上の
定数切断が指示関数に対応する。両方の冪等元で線形化は自分自身を逆に持つ。 -/
theorem exists_strict_indicator (hP : P.Monic) (a : values P (Scalar.toChartMap x)) :
    letI := (Scalar.toChartMap x).toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra Γ(B, ⊤) D),
    ∃ (V : B.Etale) (y : (lifts x).obj V) (r : (overBase V).left ⟶ Spec (.of D))
      (hr : r ≫ Spec.map (ofHom (algebraMap Γ(B, ⊤) D)) = (overBase V).hom ≫ B.toSpecΓ)
      (hk : (parameterGerm x y r).comp (algebraMap Γ(B, ⊤) D) = sectionGerm x (wholeLift x))
      (z : AdjoinRoot (P.map (algebraMap Γ(B, ⊤) D))) (hz : IsIdempotentElem z)
      (e : AdjoinRoot (P.map (Scalar.toChartMap x))),
      let u := strictImage x y P r hk z
      (PrimeSpectrum.basicOpen e).carrier = {fiberPointsEquiv hP (Scalar.toChartMap x) a} ∧
      IsIdempotentElem e ∧ IsIdempotentElem u ∧
      AdjoinRoot.map (toField x) _ _ (toField_map_dvd x (wholeLift x) P) u = e ∧
      (∀ v, IsIdempotentElem v →
        AdjoinRoot.map (toField x) _ _ (toField_map_dvd x (wholeLift x) P) v = e → v = u) ∧
      Function.Involutive (fun v => (2 * e - 1) * v) ∧
      Function.Involutive (fun v => (2 * u - 1) * v) ∧
      let T : Set ↥(Spec (.of (AdjoinRoot (P.map (algebraMap Γ(B, ⊤) D))))) :=
        (PrimeSpectrum.basicOpen z).carrier
      let R := aboveRoot (RootFamily.square B.toSpecΓ P) hr
      let hT : IsClopen T := PrimeSpectrum.isClopen_iff.mpr ⟨z, hz, rfl⟩
      let p := RootFamily.display B.toSpecΓ P
      ∀ c : Λ, (globalStalk x Λ hP).symm (Set.indicator {a} (fun _ => c)) =
        germ x (direct p Λ).val V y
          ((LocallyConstant.const _ (ULift.up c)).indicator (hT.preimage R.continuous)) := by
  letI := (Scalar.toChartMap x).toAlgebra
  let D := Parameter (AdjoinRoot.powerBasis' hP).basis
  haveI := discreteTopology (hP.map (Scalar.toChartMap x))
  obtain ⟨e, he, ha⟩ := PrimeSpectrum.isClopen_iff.mp
    (isClopen_discrete {fiberPointsEquiv hP (Scalar.toChartMap x) a})
  obtain ⟨hD,f,z,hz,hf⟩ := exists_etale_lift (B := Ω) hP e he
  letI : Algebra.Etale Γ(B, ⊤) D := hD
  obtain ⟨V,y,r,hr,hy,hk,hg⟩ := strict_chart x f.toRingHom f.comp_algebraMap
  obtain ⟨hu,he',huniq,je,ju⟩ := strictImage_unique x y hk hP hz f hg
  refine ⟨D,_,_,V,y,r,hr,hk,z,hz,e,ha.symm,he,hu,he'.trans hf,?_,?_,ju,?_⟩
  · exact fun v hv hv' => huniq v hv (hv'.trans hf.symm)
  · rw [← hf]
    exact je
  · intro T R hT p c
    apply (globalStalk x Λ hP).symm_apply_eq.mpr
    exact (globalStalk_indicator x Λ hP a y hr z hz c f hy (by rw [hf]; exact ha.symm)).symm

/-- 補題D.6 の相異なる根は有限個。モニック性から Artin 性を得る。 -/
theorem finite_global_values (hP : P.Monic) : Finite (values P (Scalar.toChartMap x)) := by
  have := (hP.map (Scalar.toChartMap x)).finite_adjoinRoot
  have := IsArtinianRing.of_finite Ω (AdjoinRoot (P.map (Scalar.toChartMap x)))
  exact Finite.of_injective _ (fiberPointsEquiv hP (Scalar.toChartMap x)).injective

/-- 補題D.6 の任意の関数の逆像は、`exists_strict_indicator` で一意な冪等元から
得た各根の芽の和。モニック性による有限性を使い、空の根集合も許す。 -/
theorem globalStalk_symm_sum (hP : P.Monic) (s : values P (Scalar.toChartMap x) → Λ) :
    letI := finite_global_values x hP
    letI := Fintype.ofFinite (values P (Scalar.toChartMap x))
    (globalStalk x Λ hP).symm s =
      ∑ a, (globalStalk x Λ hP).symm (Set.indicator {a} (fun _ => s a)) := by
  classical
  letI := finite_global_values x hP
  letI := Fintype.ofFinite (values P (Scalar.toChartMap x))
  rw [← map_sum]
  congr 1
  funext b
  simp [Finset.sum_apply]

end SHIGURE.Diagnostic.Spectral
