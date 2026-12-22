import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialCoefficients
import Formal.SHIGURE.Part7.LocalReconstruction.SheafPolynomialComparisons
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsModules
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationLocalDegree

/-! # Descent of polynomial and linear observations on module sheaves

## Implementation notes

For Theorem 22.2a(3) the two objects in the Hom of Theorem 10.3 are the
unit and the actual symmetric coefficient module. For linear comparisons
they are the given carrier modules themselves. The identification on every
chart is the original pullback, with the unit and coefficient comparisons
made explicit. The last construction starts with local graph tables on a
cover and their ordinary overlap equations. No global operation or choice
of compatible coefficient representatives occurs among its inputs.
-/

universe u v

namespace SHIGURE.Reconstruction.SheafPolynomial

open AlgebraicGeometry CategoryTheory Opposite PolynomialRealizations SchemeDescent
  RealizationFamilies MinimalScheme

noncomputable section

variable {X : Scheme.{u}} {ι : Type v} {U : ι → Scheme.{u}} {E F : X.Modules}

/-- The precise module pseudofunctor in Theorem 10.3. -/
abbrev moduleFamily := quasiCoherentModulesPseudofunctor.{u}

/-- The actual quasi-coherent module in the corresponding fiber. -/
abbrev coherent (E : X.Modules) (h : IsQuasiCoherentModule E) :
    moduleFamily.obj (.mk (op X)) := ⟨E, h⟩

/-- Morphisms on the genuine pair and triple intersections of the coefficient cover. -/
abbrev PairMaps (f : ∀ i, U i ⟶ X) (hE : IsQuasiCoherentModule E)
    (hF : IsQuasiCoherentModule F) :=
  (CoeffPairs.comparison moduleFamily f).obj (coherent E hE) ⟶
    (CoeffPairs.comparison moduleFamily f).obj (coherent F hF)

/-- The full subcategory of quasi-coherent modules retains every original module map. -/
def coherentHomEquiv (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F) :
    (E ⟶ F) ≃ (coherent E hE ⟶ coherent F hF) where
  toFun k := ⟨k⟩
  invFun k := k.hom
  left_inv _ := rfl
  right_inv _ := rfl

section Cover

variable (f : ∀ i, U i ⟶ X) [(CoeffPairs.comparison moduleFamily f).IsEquivalence]

/-- Transfer full Hom recovery along the comparison of Theorem 10.3. -/
def pairEquiv (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F) :
    (E ⟶ F) ≃ PairMaps f hE hF :=
  (coherentHomEquiv hE hF).trans
    (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful
      (CoeffPairs.comparison moduleFamily f)).homEquiv

/-- The local arrow read at an index is the pullback of the original module map. -/
theorem pairEquiv_app (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F)
    (k : E ⟶ F) (i : ι) :
    (((CoeffPairs.extend moduleFamily f).map (pairEquiv f hE hF k)).hom i).hom =
      (Scheme.Modules.pullback (f i)).map k := rfl

/-- Linear comparison tables correspond to every compatible family of local maps. -/
def Comparison.descent (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F) :
    Comparison E F ≃ PairMaps f hE hF :=
  (Comparison.equiv E F).symm.trans (pairEquiv f hE hF)

/-- The point graphs on each chart are exactly the pulled comparisons. -/
theorem Comparison.descent_points (hE : IsQuasiCoherentModule E) (hF : IsQuasiCoherentModule F)
    (G : Comparison E F) (i : ι) :
    (Comparison.read (((CoeffPairs.extend moduleFamily f).map
      (Comparison.descent f hE hF G)).hom i).hom).points = G.points.pullback (f i) :=
  G.points_pullback (f i)

/-- The bounded polynomial graph is recovered from the original compatible
sections of the symmetric coefficient module. -/
def Graph.descent (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    {G : Graph E F // G.Bounded d} ≃
      PairMaps f (unitModule_isQuasiCoherent X)
        (symmetricCoefficientSheaf_quasiCoherent E F hE hF d) :=
  (Graph.coefficientEquiv E F hE hF d).symm.trans (pairEquiv f _ _)

/-- On every chart the map in the pair data gives the actual recovered
coefficient with the canonical unit and symmetric-power identifications. -/
theorem Graph.descent_coefficient (hE : IsFiniteLocallyFreeModule E)
    (hF : IsFiniteLocallyFreeModule F) (d : ℕ) (G : Graph E F) (h : G.Bounded d) (i : ι) :
    (Graph.coefficientEquiv _ _ hE.pullback hF.pullback d).symm
        ⟨G.pullback (f i), h.pullback (f i) hE hF⟩ =
      (unitModulePullbackIso (f i)).inv ≫
        (((CoeffPairs.extend moduleFamily f).map
          (Graph.descent f hE hF d ⟨G, h⟩)).hom i).hom ≫
          (symmetricCoefficientPullbackIso (f i) E F hE hF d).hom :=
  Graph.recovered_pullback (f i) hE hF d G h

end Cover

/-- Theorem 10.3 on an arbitrary fppf cover applied to the symmetric coefficient. -/
def Graph.fppfDescent (cover : FppfCover.{u,v} X)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    {G : Graph E F // G.Bounded d} ≃
      PairMaps cover.f (unitModule_isQuasiCoherent X)
        (symmetricCoefficientSheaf_quasiCoherent E F hE hF d) := by
  letI := CoeffPairs.fppfModules_isEquivalence cover
  exact Graph.descent cover.f hE hF d

/-- Theorem 10.3 for all Zariski covers and their actual intersections. -/
def Graph.openDescent (cover : Scheme.OpenCover.{v} X)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ) :
    {G : Graph E F // G.Bounded d} ≃
      PairMaps cover.f (unitModule_isQuasiCoherent X)
        (symmetricCoefficientSheaf_quasiCoherent E F hE hF d) := by
  letI := CoeffPairs.zariskiModules_isEquivalence cover
  exact Graph.descent cover.f hE hF d

/-- Vanishing of all the high coefficients is local for the fppf topology. -/
theorem Graph.bounded_iff_cover (cover : FppfCover.{u,v} X)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F)
    (G : Graph E F) (d : ℕ) :
    G.Bounded d ↔ ∀ i, (G.pullback (cover.f i)).Bounded d := by
  refine ⟨fun h i => h.pullback (cover.f i) hE hF, fun h => ?_⟩
  apply (G.bounded_iff d).mpr
  apply HasSheafDegreeLE.of_fppf_pullbacks cover hE hF d G.natural
  intro i
  rw [← Graph.natural_pullback]
  exact (Graph.bounded_iff _ d).mp (h i)

/-- Ordinary compatibility of local graphs gives a unique global bounded graph.
The overlap conditions require equality on the original test points. -/
theorem Graph.glue (cover : FppfCover.{u,v} X)
    (hE : IsFiniteLocallyFreeModule E) (hF : IsFiniteLocallyFreeModule F) (d : ℕ)
    (G : ∀ i, Graph ((Scheme.Modules.pullback (cover.f i)).obj E)
      ((Scheme.Modules.pullback (cover.f i)).obj F))
    (bounded : ∀ i, (G i).Bounded d)
    (compatible : ∀ {W : Scheme.{u}} (q : W ⟶ X) {i j : cover.I₀}
      (p : W ⟶ cover.X i) (r : W ⟶ cover.X j)
      (hp : p ≫ cover.f i = q) (hr : r ≫ cover.f j = q),
      polynomialOperationAtComposite (cover.f i) p q hp E F (G i).natural =
        polynomialOperationAtComposite (cover.f j) r q hr E F (G j).natural) :
    ∃! K : Graph E F, K.Bounded d ∧ ∀ i, K.pullback (cover.f i) = G i := by
  obtain ⟨η, degree, recovers⟩ :=
    exists_polynomialOperation_of_fppf cover E F hE hF d (fun i => (G i).natural)
      (fun i => ((G i).bounded_iff d).mp (bounded i)) compatible
  refine ⟨Graph.read η, ⟨(Graph.bounded_read_iff η d).mpr degree, ?_⟩, ?_⟩
  · intro i
    apply (Graph.equiv _ _).symm.injective
    change ((Graph.read η).pullback (cover.f i)).natural = (G i).natural
    rw [Graph.natural_pullback, Graph.natural_read, recovers]
  · intro K h
    apply (Graph.equiv _ _).symm.injective
    change K.natural = (Graph.read η).natural
    rw [Graph.natural_read]
    apply SheafNaturalMap.eq_of_fppf_pullbacks cover hF.quasiCoherent
    intro i
    rw [← Graph.natural_pullback, h.2, recovers]

end

end SHIGURE.Reconstruction.SheafPolynomial
