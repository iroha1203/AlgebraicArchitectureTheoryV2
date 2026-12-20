import Formal.SHIGURE.Part5.Spectral.SpectrumStrict

/-!
# 補題D.6　基本開集合を与える冪等元の芽と一意性

## Implementation notes

厳密局所環への一意な持ち上げを、近傍を与えるパラメータ射で計算する。
剰余体と幾何点の体を同一視せず、後者への評価の核が極大イデアルであることを
使う一意性定理に帰着する。線形化は同じ冪等元で計算し、標数制限を避ける。
-/

open CategoryTheory AlgebraicGeometry CommRingCat SHIGURE.FiniteRoot
open SHIGURE.Diagnostic
noncomputable section
universe u
namespace SHIGURE.SmallEtale

variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (x : Spec (.of Ω) ⟶ B) {P : Polynomial Γ(B, ⊤)}
  {D : Type u} [CommRing D] [Algebra Γ(B, ⊤) D] {V : B.Etale}
  (y : (lifts x).obj V) {r : (overBase V).left ⟶ Spec (.of D)}
  (hk : (parameterGerm x y r).comp (algebraMap Γ(B, ⊤) D) = sectionGerm x (wholeLift x))

/-- 補題D.6 の近傍上の根代数を厳密局所環へ移す写像。
`hk` は `strict_chart` の与える係数の整合性。 -/
def strictImage (P : Polynomial Γ(B, ⊤)) (r : (overBase V).left ⟶ Spec (.of D))
    (hk : (parameterGerm x y r).comp (algebraMap Γ(B, ⊤) D) = sectionGerm x (wholeLift x)) :
    AdjoinRoot (P.map (algebraMap Γ(B, ⊤) D)) →+*
      AdjoinRoot (P.map (sectionGerm x (wholeLift x))) :=
  AdjoinRoot.map (parameterGerm x y r) _ _ (by rw [Polynomial.map_map, hk])

/-- 補題D.6 の根代数の元を細分に沿って移す計算則。
`strict_chart` の係数の整合性で多項式の整除を得る。 -/
theorem strictImage_apply (z : AdjoinRoot (P.map (algebraMap Γ(B, ⊤) D))) :
    strictImage x y P r hk z =
      AdjoinRoot.map (parameterGerm x y r) _ _ (by rw [Polynomial.map_map, hk]) z := rfl

/-- 補題D.6 の指定解を通る細分上の冪等元が表す一意な持ち上げ。
モニック性を一意性に使い、係数の二つの条件は `strict_chart` から得る。
幾何点の体への評価には分離閉性で十分。 -/
theorem strictImage_unique (hP : P.Monic)
    {z : AdjoinRoot (P.map (algebraMap Γ(B, ⊤) D))} (hz : IsIdempotentElem z) :
    letI := (Scalar.toChartMap x).toAlgebra
    ∀ (f : D →ₐ[Γ(B, ⊤)] Ω), (toField x).comp (parameterGerm x y r) = f.toRingHom →
      let e := AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f) z
      let u := strictImage x y P r hk z
      IsIdempotentElem u ∧
        AdjoinRoot.map (toField x) _ _ (toField_map_dvd x (wholeLift x) P) u = e ∧
        (∀ v, IsIdempotentElem v →
          AdjoinRoot.map (toField x) _ _ (toField_map_dvd x (wholeLift x) P) v = e → v = u) ∧
        Function.Involutive (fun v => (2 * e - 1) * v) ∧
        Function.Involutive (fun v => (2 * u - 1) * v) := by
  letI := (Scalar.toChartMap x).toAlgebra
  intro f hf e u
  have hu : IsIdempotentElem u := hz.map (strictImage x y P r hk)
  have he : IsIdempotentElem e := hz.map (AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f))
  have h : AdjoinRoot.map (toField x) _ _ (toField_map_dvd x (wholeLift x) P) u = e := by
    dsimp only [u, strictImage]
    rw [← RingHom.comp_apply, AdjoinRoot.map_comp_map]
    congr 2
  refine ⟨hu,h,?_,idempotent_involutive he,idempotent_involutive hu⟩
  intro v hv hv'
  exact (SmallEtale.existsUnique_root_lift x (wholeLift x) hP e he).unique
    ⟨hv,hv'⟩ ⟨hu,h⟩

end SHIGURE.SmallEtale
