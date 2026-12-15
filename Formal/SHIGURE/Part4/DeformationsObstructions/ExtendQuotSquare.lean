import Formal.SHIGURE.Part4.DeformationsObstructions.ExtendQuotBase

/-!
# Scalar extension of the classical intersection (Theorem 12.9)

The ordinary tensor comparison of (12.4) multiplies representatives.
This description identifies its scalar extension with the comparison
for the two image ideals over any algebra.
-/

noncomputable section
namespace SHIGURE.LawIntersection
open CategoryTheory MonoidalCategory DerivedTensor.FlatChange
open scoped TensorProduct

universe u
variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  (I J : Ideal R)

/-- On generators of the ordinary tensor in (12.4), the second representative
acts on the first before passing to the quotient by the sum. -/
theorem ordinary_mk (x y : R) :
    (ordinary I J).hom (Ideal.Quotient.mk I x ⊗ₜ[R] Ideal.Quotient.mk J y) =
      Ideal.Quotient.mk (I ⊔ J) (y * x) := rfl

/-- The degree-zero quotient square of Theorem 12.9 commutes before
imposing flatness on the change of ambient ring. -/
theorem ordinary_change :
    (extend R S).map (ordinary I J).hom ≫ (sumIso S I J).hom =
      (distribute S (factor I) (factor J)).hom ≫
        (DerivedTensor.tensor ((extend R S).obj (factor J))).map (factorIso S I).hom ≫
        (tensorLeft (factor (imageIdeal S I))).map (factorIso S J).hom ≫
        (ordinary (imageIdeal S I) (imageIdeal S J)).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  change (R ⧸ I) ⊗[R] (R ⧸ J) at z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul a b =>
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    change (sumIso S I J).hom (pure S (X := factor (I ⊔ J)) 1
        ((ordinary I J).hom (Ideal.Quotient.mk I x ⊗ₜ[R] Ideal.Quotient.mk J y))) =
      (ordinary (imageIdeal S I) (imageIdeal S J)).hom
        ((factorIso S I).hom (pure S (X := factor I) 1 (Ideal.Quotient.mk I x)) ⊗ₜ[S]
         (factorIso S J).hom (pure S (X := factor J) 1 (Ideal.Quotient.mk J y)))
    rw [ordinary_mk, sumIso_pure, factorIso_pure, factorIso_pure, ordinary_mk]
    simp only [mul_one, map_mul]

end SHIGURE.LawIntersection
