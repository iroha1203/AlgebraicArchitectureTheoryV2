import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeChainsModel
import Formal.SHIGURE.Part4.DeformationsObstructions.CrossIso

/-!
# The intersection quotient after flat extension (Theorem 12.9)

Implementation notes. Transport the isomorphism on Tor along (12.4)
to keep the same resolution comparison throughout. A direct construction
on the quotient would require a separate proof of compatibility with Tor.
The geometric identification follows from computing this map on
representatives in the intersection, using the boundary of the ideal
sequence.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor DerivedTensor.FlatChange

open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- The third isomorphism of (12.4) as a module isomorphism. -/
def firstIso : tor (factor I) (factor J) 1 ≅ ModuleCat.of R (excess I J) :=
  (first I J).toModuleIso

/-- The extension isomorphism on the intersection quotient supplied by Tor. -/
def excessIso :
    (extend R S).obj (ModuleCat.of R (excess I J)) ≅
      ModuleCat.of S (excess (imageIdeal S I) (imageIdeal S J)) :=
  (extend R S).mapIso (firstIso I J).symm ≪≫ quotientTorIso S I J 1 ≪≫
    firstIso (imageIdeal S I) (imageIdeal S J)

/-- An actual common residual element in the new ambient ring. -/
def imageElement (x : ↥(I ⊓ J)) : ↥(imageIdeal S I ⊓ imageIdeal S J) :=
  ⟨algebraMap R S x.val, Ideal.mem_map_of_mem _ x.property.1, Ideal.mem_map_of_mem _ x.property.2⟩

/-- Passing through the intersection quotient commutes with extension of Tor. -/
theorem excessIso_comm :
    (extend R S).map (firstIso I J).hom ≫ (excessIso S I J).hom =
      (quotientTorIso S I J 1).hom ≫ (firstIso (imageIdeal S I) (imageIdeal S J)).hom := by
  simp only [excessIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

end SHIGURE.LawIntersection
