import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsModel

/-!
# Flat base change on the homology of the derived intersection (Theorem 12.9)

The comparison first uses the extended resolution, then changes the
resolution of the first quotient and the coefficients of the second.
Naturality of the Tor identification in each variable relates these
last two steps to the maps on the tensor complexes.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory HomologicalComplex DerivedTensor DerivedTensor.FlatChange

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- In degree n of (12.4), the chain comparison for a flat extension
induces the base change isomorphism on Tor of the two quotient modules. -/
theorem chainChange_homology (n : ℕ) :
    (extend R S).map (torIso (resolution (factor I)) (factor J) n).hom ≫
        (homologyIso S (chains I J) n).hom ≫ homologyMap (chainChange S I J) n =
      (quotientTorIso S I J n).hom ≫
        (torIso (resolution (factor (imageIdeal S I))) (factor (imageIdeal S J)) n).hom := by
  let P := resolution (factor I)
  let Q := resolution (factor (imageIdeal S I))
  let M := (extend R S).obj (factor J)
  have h₀ : CommSq (torChange S P (factor J) n).hom
      ((extend R S).map (torIso P (factor J) n).hom ≫ (homologyIso S (chains I J) n).hom)
      (torIso (resolved S P) M n).hom (homologyMap (complexIso S P (factor J)).hom n) := by
    constructor
    rw [← Iso.eq_comp_inv, Category.assoc, Category.assoc]
    rfl
  have h₁ := CommSq.mk (torIso_first (factorIso S I).hom (resolved S P) Q M n)
  have h₂ := CommSq.mk (torIso_natural Q (factorIso S J).hom n)
  rw [← Category.assoc, chainChange, homologyMap_comp, homologyMap_comp]
  exact (h₀.horiz_comp (h₁.horiz_comp h₂)).w.symm

/-- Theorem 12.9 for the tensor complexes. Flat base change compares
the free resolutions by a quasi-isomorphism in all homological degrees. -/
theorem chainChange_quasiIso : QuasiIso (chainChange S I J) := by
  refine (quasiIso_iff _).mpr fun n => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_
  have h := chainChange_homology S I J n
  rw [← Category.assoc] at h
  exact IsIso.of_isIso_fac_left h

end SHIGURE.LawIntersection
