import Formal.SHIGURE.Part4.DeformationsObstructions.ChangeExcessModel
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotIdeal

/-!
# Flat extension of the tensor containing the intersection quotient (Theorem 12.9)

Implementation notes. The connecting map for the coefficient sequence of J
lands in (R/I) ⊗ J. Comparing this whole module keeps the two coefficient
maps visible in the naturality square. Passing directly to the quotient
in (12.4) would hide their action on the representatives 1 ⊗ x.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor DerivedTensor.FlatChange
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (I J : Ideal R)

/-- The comparison on the target of the connecting map in (12.4).
Flatness identifies the extension of J with its image ideal in S. -/
def tensorChange :
    (extend R S).obj ((tensor (ModuleCat.of R J)).obj (factor I)) ⟶
      (tensor (ModuleCat.of S (imageIdeal S J))).obj (factor (imageIdeal S I)) :=
  (distribute S (factor I) (ModuleCat.of R J)).hom ≫
    (tensor ((extend R S).obj (ModuleCat.of R J))).map (factorIso S I).hom ≫
    (MonoidalCategory.tensorLeft (factor (imageIdeal S I))).map (idealIso S J).hom

/-- On the representatives used by `toTensor` in (12.4), the flat comparison
`tensorChange` acts by the ambient algebra map on the common residual. -/
theorem tensorChange_element (x : ↥(I ⊓ J)) :
    tensorChange S I J
        (pure S (X := (tensor (ModuleCat.of R J)).obj (factor I)) 1 (toTensor I J x)) =
      toTensor (imageIdeal S I) (imageIdeal S J) (imageElement S I J x) := by
  let y : J := ⟨x.val, x.property.2⟩
  let z : imageIdeal S J := ⟨(imageElement S I J x).val, (imageElement S I J x).property.2⟩
  have hy : (idealIso S J).hom (pure S (X := ModuleCat.of R J) 1 y) = z :=
    Subtype.ext ((idealIso_pure S J 1 y).trans (mul_one _))
  change (factorIso S I).hom (pure S (X := factor I) 1 (Ideal.Quotient.mk I 1)) ⊗ₜ[S]
      (idealIso S J).hom (pure S (X := ModuleCat.of R J) 1 y) =
    Ideal.Quotient.mk (imageIdeal S I) 1 ⊗ₜ[S] z
  rw [factorIso_pure, hy, map_one (algebraMap R S), mul_one]

end SHIGURE.LawIntersection
