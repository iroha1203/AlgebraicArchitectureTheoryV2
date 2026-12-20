import Formal.SHIGURE.Part5.Spectral.SpectrumGeneral

/-!
# 補題D.6　近傍へ降ろした冪等元の芽の評価

## Implementation notes

冪等元の基本開集合を `aboveRoot` で近傍上の根スキームへ引き戻す。
`fiberTo_aboveRoot` によってこの集合の幾何ファイバーを計算するので、
近傍全体で根が分裂するという仮定を置かずに各根の指示関数を得る。
-/

open CategoryTheory AlgebraicGeometry CommRingCat
noncomputable section
universe u
namespace SHIGURE.Diagnostic.Spectral

open SHIGURE.FiniteRoot SHIGURE.SmallEtale
variable {B : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  (x : Spec (.of Ω) ⟶ B) {P : Polynomial Γ(B, ⊤)} (Λ : Type u) [Ring Λ]

/-- 補題D.6 の `globalStalk` の計算則。モニック性と幾何点は本文の仮定。
`hr` と `hy` は近傍と指定点の射影条件であり、`hz` と `ha` は一つの根を
切り出す冪等元をこの近傍へ降ろしたときの冪等性と剰余値を表す。 -/
theorem globalStalk_indicator (hP : P.Monic) (a : values P (Scalar.toChartMap x))
    {D : Type u} [CommRing D] [Algebra Γ(B, ⊤) D] {V : B.Etale} (y : (lifts x).obj V)
    {r : (overBase V).left ⟶ Spec (.of D)}
    (hr : r ≫ Spec.map (ofHom (algebraMap Γ(B, ⊤) D)) = (overBase V).hom ≫ B.toSpecΓ)
    (z : AdjoinRoot (P.map (algebraMap Γ(B, ⊤) D))) (hz : IsIdempotentElem z) (c : Λ) :
    letI := (Scalar.toChartMap x).toAlgebra
    ∀ (f : D →ₐ[Γ(B, ⊤)] Ω), arrow x y ≫ r = Spec.map (ofHom f.toRingHom) →
      (PrimeSpectrum.basicOpen (AdjoinRoot.map f.toRingHom _ _ (map_dvd_map P f) z)).carrier =
        ({fiberPointsEquiv hP (Scalar.toChartMap x) a} : Set _) →
      let T : Set ↥(Spec (.of (AdjoinRoot (P.map (algebraMap Γ(B, ⊤) D))))) :=
        (PrimeSpectrum.basicOpen z).carrier
      let R := aboveRoot (RootFamily.square B.toSpecΓ P) hr
      let hT : IsClopen T := PrimeSpectrum.isClopen_iff.mpr ⟨z, hz, rfl⟩
      let p := RootFamily.display B.toSpecΓ P
      globalStalk x Λ hP (germ x (direct p Λ).val V y
        ((LocallyConstant.const _ (ULift.up c)).indicator (hT.preimage R.continuous))) =
        Set.indicator {a} (fun _ => c) := by
  letI := (Scalar.toChartMap x).toAlgebra
  intro f hy ha T R hT p
  let h := RootFamily.square B.toSpecΓ P
  let e := rootFiberIso h x (spec_toChartMap x)
  have he : (e.inv ≫ fiberTo x p y ≫ R) ⁻¹' T = {fiberPointsEquiv hP (Scalar.toChartMap x) a} := by
    rw [fiberTo_aboveRoot h x (spec_toChartMap x) f y hr hy, Iso.inv_hom_id_assoc]
    exact ha
  funext b
  have hb : e.inv (fiberPointsEquiv hP (Scalar.toChartMap x) b) ∈
      fiberTo x p y ⁻¹' (R ⁻¹' T) ↔ b = a := by
    change fiberPointsEquiv hP (Scalar.toChartMap x) b ∈ (e.inv ≫ fiberTo x p y ≫ R) ⁻¹' T ↔ _
    rw [he, Set.mem_singleton_iff]
    exact (fiberPointsEquiv hP _).injective.eq_iff
  rw [globalStalk, rootStalk_apply, rootSections_apply]
  refine (congrArg ULift.down (readFiber_indicator x p Λ y (hT.preimage R.continuous)
    (ULift.up c) (e.inv (fiberPointsEquiv hP (Scalar.toChartMap x) b)))).trans ?_
  by_cases hba : b = a
  · rw [Set.indicator_of_mem (hb.mpr hba), Set.indicator_of_mem (Set.mem_singleton_iff.mpr hba)]
  · rw [Set.indicator_of_notMem (mt hb.mp hba),
      Set.indicator_of_notMem (mt Set.mem_singleton_iff.mp hba)]
    rfl

end SHIGURE.Diagnostic.Spectral
