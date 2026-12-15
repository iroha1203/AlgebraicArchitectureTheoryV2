import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsHomology

/-!
# All nonpositive degrees of the derived intersection (Theorem 12.9)

The homology comparison uses the extension of homology and the change
of grading. The Tor comparison is independently defined on the two
quotient modules and is induced by the map of tensor complexes.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory HomologicalComplex DerivedTensor DerivedTensor.FlatChange

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- The map after regrading is a quasi-isomorphism. -/
theorem derivedChange_quasiIso : QuasiIso (derivedChange S I J) :=
  (quasiIso_extendMap_iff _ _ (chainChange S I J) ComplexShape.embeddingDownNat).mpr (chainChange_quasiIso S I J)

/-- Pass from extended homology to homology after extension and regrading. -/
def extendedDegree (n : ℕ) :
    (extend R S).obj ((derived I J).homology (-(n : ℤ))) ≅
      ((extendedChains S I J).extend ComplexShape.embeddingDownNat).homology (-(n : ℤ)) :=
  (extend R S).mapIso ((chains I J).extendHomologyIso
    ComplexShape.embeddingDownNat (j := n) rfl) ≪≫
  homologyIso S (chains I J) n ≪≫
  ((extendedChains S I J).extendHomologyIso ComplexShape.embeddingDownNat (j := n) rfl).symm

/-- The comparison in every degree of (12.4) commutes with base change. -/
theorem derivedChange_negative (n : ℕ) :
    (extendedDegree S I J n).hom ≫ homologyMap (derivedChange S I J) (-(n : ℤ)) ≫
        (negative (imageIdeal S I) (imageIdeal S J) n).hom =
      (extend R S).map (negative I J n).hom ≫ (quotientTorIso S I J n).hom := by
  have h := chainChange_homology S I J n
  rw [← Iso.comp_inv_eq, Category.assoc, Category.assoc] at h
  have hh := (Iso.eq_inv_comp ((extend R S).mapIso
    (torIso (resolution (factor I)) (factor J) n))).mpr h
  simp only [extendedDegree, negative, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, derivedChange,
    extendHomologyIso_hom_naturality_assoc, Iso.inv_hom_id_assoc]
  exact congrArg ((extend R S).map ((chains I J).extendHomologyIso
    ComplexShape.embeddingDownNat (j := n) rfl).hom ≫ ·) hh

/-- The classical criterion is preserved by flat extension. -/
theorem comparison_change (h : QuasiIso (comparison I J)) :
    QuasiIso (comparison (imageIdeal S I) (imageIdeal S J)) := by
  apply (comparison_iff _ _).mpr
  intro n
  exact (quotientTorIso S I J (n+1)).isZero_iff.mp
    ((extend R S).map_isZero ((comparison_iff I J).mp h n))

end SHIGURE.LawIntersection
