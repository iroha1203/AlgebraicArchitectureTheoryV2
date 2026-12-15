import Formal.SHIGURE.Part4.HomologicalFoundations.SquareClass

/-!
# Evaluation at an explicit point (Theorem 12.2)

Implementation notes. Package the input point and surjection as the
algebra action and the extension used in the conormal calculation.
The public lifting criterion uses the original maps.
-/

noncomputable section
namespace SHIGURE.SquareZero
open Algebra Conormal
universe u
variable {k R B A ι : Type u} [CommRing k] [CommRing A] [CommRing R] [CommRing B]
  [Algebra k R] [Algebra k A] [Algebra k B]
  (S : Generators k A ι) (x : A →ₐ[k] R) (π : B →ₐ[k] R) (hp : Function.Surjective π)

/-- The class in the right hand side of (12.1) at the specified point. -/
def atPoint :
    letI := x.toAlgebra
    Obstruction S.toExtension (Extension.ofSurjective π hp).Cotangent := by
  letI := x.toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq' x.comp_algebraMap.symm
  exact specified S (Extension.ofSurjective π hp)

/-- Representative of (12.1) at the original point, for every ambient lift. -/
theorem atPoint_eq :
    letI := x.toAlgebra
    ∀ f : S.toExtension.Hom (Extension.ofSurjective π hp),
      atPoint S x π hp = obstruction S.toExtension
        (Extension.ofSurjective π hp).Cotangent (Extension.Cotangent.map f) := by
  letI := x.toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq' x.comp_algebraMap.symm
  exact fun f => specified_eq S f

/-- Algebraic lifting criterion of Theorem 12.2 for the original algebra maps. -/
theorem atPoint_zero_iff (h : RingHom.ker π ^ 2 = ⊥) :
    letI := x.toAlgebra
    atPoint S x π hp = 0 ↔ ∃ g : A →ₐ[k] B, π.comp g = x := by
  letI := x.toAlgebra
  letI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq' x.comp_algebraMap.symm
  exact (specified_zero_iff S (E := Extension.ofSurjective π hp) h).trans
    ⟨fun ⟨g, hg⟩ => ⟨g, AlgHom.ext hg⟩,
      fun ⟨g, hg⟩ => ⟨g, fun a => DFunLike.congr_fun hg a⟩⟩

/-- For any ideal of the ambient polynomial ring, use the quotient presentation. -/
def quotientGenerators (I : Ideal (MvPolynomial ι k)) :
    Generators k (MvPolynomial ι k ⧸ I) ι :=
  Generators.ofAlgHom (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective

/-- The presentation used above gives exactly the input relation ideal. -/
theorem quotientGenerators_ker (I : Ideal (MvPolynomial ι k)) :
    (quotientGenerators I).toExtension.ker = I := by
  exact (Generators.ker_ofAlgHom (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective).trans
    Ideal.mk_ker

end SHIGURE.SquareZero
