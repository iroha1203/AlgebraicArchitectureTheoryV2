import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialGraphs
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialOperationDescent

/-! # Symmetric-power sections recovered from bounded module-point graphs

## Implementation notes

The coefficient sheaf is the actual output module tensored with the
bounded sum of symmetric degrees of the dual input module. For Theorem
22.2a(3) we exhibit a bijection with its original global sections and
also the unit-module Hom description needed for descent. Restricting the
result to any affine frame recovers the graph polynomial, including
over rings with nilpotents. The linear transport calculation allows
arbitrary, potentially noninvertible, module maps.
-/

universe u

namespace SHIGURE.Reconstruction.SheafPolynomial.Graph

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent MinimalScheme
  RealizationFamilies

noncomputable section

variable {X Y : Scheme.{u}} {E F E' F' : X.Modules}

/-- Theorem 22.2a(3). Intrinsic sections and bounded graph observations on
all tests recover each other, with no frame stored in either type. -/
def sectionEquiv (E F : X.Modules) (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (symmetricCoefficientSheaf E F d).val.obj (op ⊤) ≃ {G : Graph E F // G.Bounded d} :=
  (symmetricCoefficientSheafNaturalEquiv E F hE hF d).trans (boundedEquiv E F d)

/-- The same correspondence with the unit-module Hom used in module descent. -/
def coefficientEquiv (E F : X.Modules) (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    (unitModule X ⟶ symmetricCoefficientSheaf E F d) ≃ {G : Graph E F // G.Bounded d} :=
  (polynomialOperationCoefficientEquiv E F hE hF d).trans (boundedEquiv E F d)

/-- The coefficient section evaluated on an arbitrary module-valued test
point recovers exactly the recorded singleton output. -/
theorem evaluate_section (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (G : Graph E F) (h : G.Bounded d) (T : Scheme.{u}) (g : T ⟶ X)
    (x : ModulePoint E g) :
    symmetricCoefficientSectionApp E F hE hF d
      ((sectionEquiv E F hE hF d).symm ⟨G, h⟩) T g x = G.app T g x := by
  exact congrArg (fun η : SheafNaturalMap E F => η.app T g x)
    (symmetricCoefficientSectionNaturalMap_recover E F hE hF d G.natural
      ((G.bounded_iff d).mp h))

/-- Each coordinate obtained by restricting the global section and using the
given frame is exactly the polynomial assembled from the free chart graph. -/
theorem section_chart (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (G : Graph E F) (h : G.Bounded d) (U : X.affineOpens)
    {ι κ : Type u} [Finite ι] [Finite κ]
    (bE : Module.Basis ι Γ(X, U.1) (E.val.obj (op U.1)))
    (bF : Module.Basis κ Γ(X, U.1) (F.val.obj (op U.1))) (j : κ) :
    (symmetricCoefficientBasisPolynomialEquiv bE bF d
      (symmetricCoefficientSheaf_affineSectionEquiv E F hE hF U d
        ((symmetricCoefficientSheaf E F d).val.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op
          ((sectionEquiv E F hE hF d).symm ⟨G, h⟩))) j).val =
      (G.chart hE.quasiCoherent hF.quasiCoherent U bE bF).polynomial j := by
  have e : (sectionEquiv E F hE hF d).symm ⟨G, h⟩ =
      recoverSymmetricCoefficientSection E F hE hF d G.natural ((G.bounded_iff d).mp h) := rfl
  rw [e, recoverSymmetricCoefficientSection_affine E F hE hF d G.natural _
    U bE bF, recoverSymmetricCoefficientAffine_generic, chart_polynomial]

/-- Arbitrary base change preserves local boundedness on the pulled modules. -/
theorem Bounded.pullback (f : Y ⟶ X) (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) {d : ℕ} {G : Graph E F} (h : G.Bounded d) :
    (G.pullback f).Bounded d := by
  rw [bounded_iff, natural_pullback]
  exact HasSheafDegreeLE.pullback f hE hF d ((G.bounded_iff d).mp h)

/-- Theorem 22.2a(3). Coefficient transport under every morphism of base schemes
is precisely restriction of the graph to the pulled test points. -/
theorem coefficient_pullback (f : Y ⟶ X) (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (a : unitModule X ⟶ symmetricCoefficientSheaf E F d) :
    (coefficientEquiv _ _ hE.pullback hF.pullback d
        ((unitModulePullbackIso f).inv ≫ (Scheme.Modules.pullback f).map a ≫
          (symmetricCoefficientPullbackIso f E F hE hF d).hom)).val =
      (coefficientEquiv E F hE hF d a).val.pullback f := by
  apply (equiv _ _).symm.injective
  change (read _).natural = (pullback _ _).natural
  rw [natural_read, natural_pullback]
  change _ = (read _).natural.pullback f
  rw [natural_read]
  exact polynomialOperationCoefficientEquiv_pullback f E F hE hF d a

/-- Naturality also determines the assembled coefficient itself after pullback. -/
theorem recovered_pullback (f : Y ⟶ X) (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ) (G : Graph E F) (h : G.Bounded d) :
    (coefficientEquiv _ _ hE.pullback hF.pullback d).symm
        ⟨G.pullback f, h.pullback f hE hF⟩ =
      (unitModulePullbackIso f).inv ≫
        (Scheme.Modules.pullback f).map ((coefficientEquiv E F hE hF d).symm ⟨G, h⟩) ≫
        (symmetricCoefficientPullbackIso f E F hE hF d).hom := by
  apply (coefficientEquiv _ _ hE.pullback hF.pullback d).symm_apply_eq.mpr
  apply Subtype.ext
  rw [coefficient_pullback, Equiv.apply_symm_apply]

/-- Precompose the input and postcompose the output of each graph at every test. -/
def linearTransport (G : Graph E F) (p : E' ⟶ E) (w : F ⟶ F') : Graph E' F' :=
  ((read (SheafNaturalMap.ofModuleHom p)).comp G).comp (read (SheafNaturalMap.ofModuleHom w))

/-- Linear transport is computed by pulling back the original two module maps. -/
theorem linearTransport_app (G : Graph E F) (p : E' ⟶ E) (w : F ⟶ F')
    (T : Scheme.{u}) (g : T ⟶ X) (x : ModulePoint E' g) :
    (G.linearTransport p w).app T g x =
      G.app T g (x ≫ (Scheme.Modules.pullback g).map p) ≫ (Scheme.Modules.pullback g).map w := by
  have e : (G.linearTransport p w).natural = ((SheafNaturalMap.ofModuleHom p).comp
      G.natural).comp (SheafNaturalMap.ofModuleHom w) := by
    rw [linearTransport, natural_comp, natural_comp, natural_read, natural_read]
  exact congrArg (fun η : SheafNaturalMap E' F' => η.app T g x) e

/-- The intrinsic coefficient of a linear transport is contravariant on the
dual input and covariant on the output. The maps may change the ranks. -/
theorem coefficient_linearTransport (p : E' ⟶ E) (w : F ⟶ F')
    (hE : IsFiniteLocallyFreeModule E) (hE' : IsFiniteLocallyFreeModule E')
    (hF : IsFiniteLocallyFreeModule F) (hF' : IsFiniteLocallyFreeModule F') (d : ℕ)
    (a : unitModule X ⟶ symmetricCoefficientSheaf E F d) :
    (coefficientEquiv E' F' hE' hF' d
      (a ≫ tensorModuleMap w (boundedDualSheafMap p d))).val =
      (coefficientEquiv E F hE hF d a).val.linearTransport p w := by
  apply (equiv _ _).symm.injective
  change (read _).natural = (linearTransport (read _) p w).natural
  rw [natural_read, linearTransport, natural_comp, natural_comp, natural_read,
    natural_read, natural_read]
  exact polynomialOperationCoefficientEquiv_linearTransport p w hE hE' hF hF' d a

end

end SHIGURE.Reconstruction.SheafPolynomial.Graph
