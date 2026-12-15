import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatLow
import Formal.SHIGURE.Part4.HomologicalFoundations.IntersectionScalar
import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessTensor

/-!
# The boundary embedding of the intersection quotient (Theorem 12.9)

Compose three squares in the order used to define the map on Tor.
The short exact sequence is extended first, then the resolved module
and finally the coefficient sequence are identified over the target.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor DerivedTensor.FlatChange

open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- The inclusion in the tensor product used to identify Tor with the intersection. -/
abbrev boundaryMap : tor (factor I) (factor J) 1 ⟶
    (tensor (ModuleCat.of R J)).obj (factor I) :=
  ModuleCat.ofHom (firstMap I J)

/-- The embedding of the first Tor commutes with the specified change of ring. -/
theorem boundaryMap_change :
    (extend R S).map (boundaryMap I J) ≫ tensorChange S I J =
      (quotientTorIso S I J 1).hom ≫ boundaryMap (imageIdeal S I) (imageIdeal S J) := by
  have h₁ := CommSq.mk (torChange_connecting S (factor I) (idealSequence_exact J))
  have h₂ := CommSq.mk (Intersection.connecting_first (factorIso S I).hom
    (extendExact S (idealSequence_exact J))).symm
  have h₃ := CommSq.mk (connecting_natural (factor (imageIdeal S I)) (idealSequenceIso S J).hom
    (extendExact S (idealSequence_exact J)) (idealSequence_exact (imageIdeal S J)))
  exact (h₁.vert_comp (h₂.vert_comp h₃)).w

end SHIGURE.LawIntersection
