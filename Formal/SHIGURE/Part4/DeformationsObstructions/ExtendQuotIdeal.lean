import Formal.SHIGURE.Part4.DeformationsObstructions.DeltaFlatSequence
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotAmbient
import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotKernel

/-!
# The coefficient sequence after flat base change (Theorem 12.9)

Implementation notes. Exactness identifies the extended ideal with the
kernel of the extended quotient. The inclusion into the ambient ring
then determines the comparison on elements.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory DerivedTensor.FlatChange

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  [Module.Flat R S] (J : Ideal R)

/-- The flat extension of the inclusion of J identifies its source with JS. -/
def idealIso :
    (extend R S).obj (ModuleCat.of R J) ≅ ModuleCat.of S (imageIdeal S J) :=
  leftIso (extendExact S (idealSequence_exact J)) (idealSequence_exact (imageIdeal S J))
    (ambientIso R S) (factorIso S J) (quotient_square S J)

/-- The extended inclusion agrees with the inclusion of the image ideal. -/
theorem idealIso_comm :
    (idealIso S J).hom ≫ (idealSequence (imageIdeal S J)).f =
      (extend R S).map (idealSequence J).f ≫ (ambientIso R S).hom :=
  leftIso_comm (extendExact S (idealSequence_exact J)) (idealSequence_exact (imageIdeal S J))
    (ambientIso R S) (factorIso S J) (quotient_square S J)

/-- The comparison of actual short complexes used by the connecting maps. -/
def idealSequenceIso :
    (idealSequence J).map (extend R S) ≅ idealSequence (imageIdeal S J) :=
  ShortComplex.isoMk (idealIso S J) (ambientIso R S) (factorIso S J)
    (idealIso_comm S J) (quotient_square S J)

/-- The inclusion into S recovers the expected product on each pure tensor. -/
theorem idealIso_pure (s : S) (x : J) :
    ((idealIso S J).hom (pure S (X := ModuleCat.of R J) s x) : imageIdeal S J).val =
      algebraMap R S x.val * s := by
  have h := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (idealIso_comm S J))
    (pure S (X := ModuleCat.of R J) s x)
  exact h.trans (ambientIso_pure S s x.val)

end SHIGURE.LawIntersection
