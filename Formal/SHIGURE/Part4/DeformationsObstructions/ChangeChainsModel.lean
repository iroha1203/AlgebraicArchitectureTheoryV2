import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotSquare
import Formal.SHIGURE.Part4.DeformationsObstructions.FlatTorComplex

/-!
# Comparing the two tensor complexes of Theorem 12.9

Implementation notes. First distribute extension over the tensor, then
lift the first quotient isomorphism to the chosen free resolution and
apply the second quotient isomorphism termwise. We extend coefficients
in homological degrees before reindexing degree j as degree −j. This
order lets us use complexIso and homologyIso on the original resolution.
Extending the cochain complex instead would require a separate comparison
between scalar extension and reindexing.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory HomologicalComplex DerivedTensor DerivedTensor.FlatChange

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- Change both quotient modules, in the same order as the maps on chains. -/
def quotientTorIso (n : ℕ) :
    (extend R S).obj (tor (factor I) (factor J) n) ≅
      tor (factor (imageIdeal S I)) (factor (imageIdeal S J)) n :=
  torChange S (resolution (factor I)) (factor J) n ≪≫
    ((Tor' (ModuleCat.{u} S) n).mapIso (factorIso S I)).app _ ≪≫
    ((Tor' (ModuleCat.{u} S) n).obj _).mapIso (factorIso S J)

/-- Scalar extension of the very complex used to define the derived intersection. -/
abbrev extendedChains := ((extend R S).mapHomologicalComplex _).obj (chains I J)

/-- Comparison with the free resolution over the new ambient ring. -/
def chainChange : extendedChains S I J ⟶ chains (imageIdeal S I) (imageIdeal S J) :=
  (complexIso S (resolution (factor I)) (factor J)).hom ≫
    ((tensor ((extend R S).obj (factor J))).mapHomologicalComplex _).map
      (ProjectiveResolution.lift (factorIso S I).hom (resolved S (resolution (factor I)))
        (resolution (factor (imageIdeal S I)))) ≫
    modelMap (resolution (factor (imageIdeal S I))) (factorIso S J).hom

/-- Comparison in the cohomological grading of (12.4). -/
def derivedChange : (extendedChains S I J).extend ComplexShape.embeddingDownNat ⟶
    derived (imageIdeal S I) (imageIdeal S J) :=
  extendMap (chainChange S I J) ComplexShape.embeddingDownNat

end SHIGURE.LawIntersection
