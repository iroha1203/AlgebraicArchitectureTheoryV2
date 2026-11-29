import Formal.SHIGURE.Part2.Quotient.StackGeometry
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # A genuine negative algebraic-space smoothness witness

Every scheme flat over Spec ℤ has a generalizing underlying map. A scheme
mapping through Spec F₂ can therefore be flat over Spec ℤ only when empty:
the generic point of Spec ℤ is absent from its image. An étale presentation
of the nonempty scheme Spec F₂ cannot have empty chart, because its quotient
is locally surjective and hence an epimorphism of actual fppf sheaves.
-/

namespace SHIGURE.StackGeometry

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans
attribute [local instance] uliftCategory

noncomputable section

/-- A flat scheme over the integer spectrum that factors through characteristic two is empty. -/
theorem flat_characteristicTwo_scheme_isEmpty {U : Scheme.{0}}
    (q : U ⟶ Spec (CommRingCat.of (ZMod 2)))
    [Flat (q ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))] : IsEmpty U := by
  refine ⟨fun z => ?_⟩
  let f := q ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))
  let η : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
  have hs : η ⤳ f z := (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
  obtain ⟨z', _, hz'⟩ := (Flat.generalizingMap f) hs
  have htwo : (2 : ℤ) ∈ (f z').asIdeal := by
    change (2 : ZMod 2) ∈ (q z').asIdeal
    simpa only [show (2 : ZMod 2) = 0 by decide] using (q z').asIdeal.zero_mem
  rw [hz'] at htwo
  exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp htwo)

/-- The quotient of an étale presentation of the characteristic-two scheme cannot have an empty chart. -/
private theorem characteristicTwo_presentation_chart_nonempty
    (r : EtaleRelationPresentation (representedSchemeAlgebraicSpace
      (Spec (CommRingCat.of (ZMod 2)))).sheaf) : Nonempty r.chart := by
  by_contra hn
  haveI : IsEmpty r.chart := not_nonempty_iff.mp hn
  let J := SchemeDescent.fppfTopology
  let φ : J.yoneda.obj r.chart ⟶ (representedSchemeAlgebraicSpace
      (Spec (CommRingCat.of (ZMod 2)))).sheaf := ⟨r.quotient⟩
  haveI : Sheaf.IsLocallySurjective φ := r.locallySurjective
  haveI : Epi φ := inferInstance
  let g₀ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : ZMod 2)))
  let g₁ := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ZMod 2)))
  have he : φ ≫ J.yoneda.map g₀ = φ ≫ J.yoneda.map g₁ := by
    ext S a
    let a' : S.unop ⟶ r.chart := a
    haveI : IsEmpty (S.unop : Scheme) := Function.isEmpty (fun z : S.unop => a' z)
    exact isInitialOfIsEmpty.hom_ext _ _
  have hh := (cancel_epi φ).mp he
  have hg := congrArg (fun m => m.val.app (op (Spec (CommRingCat.of (ZMod 2)))) (𝟙 _)) hh
  change (𝟙 _) ≫ g₀ = (𝟙 _) ≫ g₁ at hg
  simp only [Category.id_comp] at hg
  have hx := congrArg (fun m => m.hom Polynomial.X) (Spec.map_injective hg)
  simp at hx

/-- An empty chart cannot be an étale presentation of the nonempty characteristic-two scheme. -/
theorem characteristicTwo_no_empty_etalePresentation :
    ¬ ∃ r : EtaleRelationPresentation (representedSchemeAlgebraicSpace
      (Spec (CommRingCat.of (ZMod 2)))).sheaf, IsEmpty r.chart := by
  rintro ⟨r, hr⟩
  letI := hr
  exact isEmptyElim (Classical.choice (characteristicTwo_presentation_chart_nonempty r))

/-- Spec F₂ over Spec ℤ fails space smoothness for every possible étale presentation, not merely the identity chart. -/
theorem characteristicTwo_not_smoothOver :
    ¬ (representedSchemeAlgebraicSpace (Spec (CommRingCat.of (ZMod 2)))).SmoothOver
      (representedSchemeMap (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))))) := by
  rintro ⟨r, f, ⟨over⟩, hf⟩
  let q := r.quotient.app (op r.chart) (𝟙 r.chart)
  have hq : q ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))) = f := by
    have he := Discrete.eq_of_hom
      (((over.hom.as.app (.mk (op r.chart))).toNatTrans).app (ULift.up (Discrete.mk (𝟙 r.chart))))
    change q ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2))) = (𝟙 r.chart) ≫ f at he
    simpa only [Category.id_comp] using he
  haveI : Smooth f := hf
  haveI : Flat (q ≫ Spec.map (CommRingCat.ofHom (Int.castRingHom (ZMod 2)))) := by
    rw [hq]
    infer_instance
  haveI : IsEmpty r.chart := flat_characteristicTwo_scheme_isEmpty q
  exact isEmptyElim (Classical.choice (characteristicTwo_presentation_chart_nonempty r))

end
end SHIGURE.StackGeometry
