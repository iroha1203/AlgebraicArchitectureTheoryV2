import Formal.SHIGURE.Part4.HomologicalFoundations.ComparisonTruncation

/-!
# The natural derived comparison for arbitrary presentations (C.1)

The canonical comparison for the standard presentation transports to
every small polynomial presentation. Any lift of the identity between
presentations makes the comparison commute in the derived category.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Algebra
universe u w
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)
    [HasDerivedCategory.{w} (ModuleCat.{u} A)] {ι κ : Type u}

/-- Appendix C.1, comparison 1, for an arbitrary family of generators. -/
def presentationIso (S : Generators k A ι) :
    DerivedCategory.Q.obj ((cochain A).truncGE (-1)) ≅
      DerivedCategory.Q.obj (Conormal.cochain S.toExtension) :=
  standardIso A ≪≫ Conormal.derivedChange (generators A 0) S

/-- Naturality with respect to every presentation morphism over A. -/
theorem presentationIso_natural (S : Generators k A ι) (T : Generators k A κ)
    (f : S.toExtension.Hom T.toExtension) :
    (presentationIso A S).hom ≫ Conormal.derivedMap f = (presentationIso A T).hom := by
  rw [presentationIso, presentationIso, Iso.trans_hom, Iso.trans_hom, Category.assoc,
    Conormal.derivedChange_natural]

/-- The comparison for the polynomial surjection of (C.1), oriented
from the given two-term complex to the canonical truncation. -/
def surjectionIso (p : MvPolynomial ι k →ₐ[k] A) (hp : Function.Surjective p) :
    DerivedCategory.Q.obj (Conormal.cochain (Generators.ofAlgHom p hp).toExtension) ≅
      DerivedCategory.Q.obj ((cochain A).truncGE (-1)) :=
  (presentationIso A (Generators.ofAlgHom p hp)).symm

end SHIGURE.Cotangent
