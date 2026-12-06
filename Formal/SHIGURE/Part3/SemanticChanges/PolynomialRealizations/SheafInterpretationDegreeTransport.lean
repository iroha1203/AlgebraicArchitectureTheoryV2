import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SymmetricCoefficientMapPullback

/-! # Degree reflection under the actual input isomorphism

This API supports Proposition 7.9(4)'s structural term-weight criterion.
Finite local freeness is supplied by the original model carriers. An actual
linear input isomorphism preserves and reflects the independent generic
degree test; its inverse is used explicitly, without any assumption on the
degree of the operation before transport.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X : Scheme.{u}}

/-- API for the actual input-coproduct comparison: both directions follow from
linear precomposition and native cancellation, with no new degree premise. -/
theorem HasSheafDegreeLE.precomp_iso_iff {E E' F : X.Modules}
    (p : E' ≅ E) (hE : IsFiniteLocallyFreeModule E)
    (hE' : IsFiniteLocallyFreeModule E') (hF : IsFiniteLocallyFreeModule F)
    (d : ℕ) (η : SheafNaturalMap E F) :
    HasSheafDegreeLE E' F d ((SheafNaturalMap.ofModuleHom p.hom).comp η) ↔
      HasSheafDegreeLE E F d η := by
  constructor
  · intro bounded
    have original := bounded.precomp p.inv hE' hE hF d
    have cancels :
        (SheafNaturalMap.ofModuleHom p.inv).comp
          ((SheafNaturalMap.ofModuleHom p.hom).comp η) = η := by
      apply SheafNaturalMap.ext
      intro T g x
      change η.app T g
        ((x ≫ (Scheme.Modules.pullback g).map p.inv) ≫
          (Scheme.Modules.pullback g).map p.hom) = η.app T g x
      rw [Category.assoc, ← Functor.map_comp, p.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    rw [cancels] at original
    exact original
  · intro bounded
    exact bounded.precomp p.hom hE hE' hF d

end SHIGURE.PolynomialRealizations
