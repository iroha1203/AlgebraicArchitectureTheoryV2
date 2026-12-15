import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorComplex

/-! # Naturality of flat extension on homology (Theorem 12.9) -/

noncomputable section
namespace SHIGURE.DerivedTensor.FlatChange
open CategoryTheory HomologicalComplex
universe u

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] {K L : ChainComplex (ModuleCat.{u} R) ℕ}

/-- Flat extension commutes with the homology map of any chain map. -/
theorem homologyIso_natural (f : K ⟶ L) (n : ℕ) :
    (extend R S).map (homologyMap f n) ≫ (homologyIso S L n).hom =
      (homologyIso S K n).hom ≫
        homologyMap (((extend R S).mapHomologicalComplex _).map f) n := by
  letI := finiteLimits (R := R) S
  exact ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ n).map f)
    (extend R S)

end SHIGURE.DerivedTensor.FlatChange
