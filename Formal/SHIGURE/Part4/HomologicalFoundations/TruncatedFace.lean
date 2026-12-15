import Formal.SHIGURE.Part4.HomologicalFoundations.CotangentForms

/-!
# Comparing the first two faces of the polynomial resolution (C.1)

Use the two lifts from simplicial degree one to degree zero. Their
difference modulo the square of the relation ideal is a derivation.
On normalized forms the second face vanishes, leaving the differential
of the conormal complex.
-/

noncomputable section
namespace SHIGURE.Cotangent
open CategoryTheory Simplicial Algebra.Extension PolynomialResolution
universe u
variable {k : Type u} [CommRing k] (A : CommAlgCat.{u} k)

/-- An algebra face, retaining the maps to the common augmentation. -/
abbrev face {n : ℕ} (i : Fin (n+2)) : (presentation A (n+1)).Hom (presentation A n) :=
  operator A (SimplexCategory.δ i).toOrderHom

/-- A face on underlying polynomials. -/
abbrev polyFace {n : ℕ} (i : Fin (n+2)) : stage A (n+2) →ₐ[k] stage A (n+1) :=
  pull A (SimplexCategory.δ i).toOrderHom

/-- A simplicial face acts on differentials by the same substitution. -/
theorem face_form {n : ℕ} (i : Fin (n+2)) (x : stage A (n+2)) :
    (forms A).δ i (form A (n+1) x) = form A n (polyFace A i x) :=
  operator_form A (m := n) (n := n+1) _ x

/-- The map to the conormal module prior to normalization. -/
def difference : (presentation A 1).CotangentSpace →ₗ[A] (presentation A 0).Cotangent :=
  (face A (0 : Fin 2)).sub (face A (1 : Fin 2))

/-- On an exact form the comparison uses the actual difference of the faces. -/
theorem difference_form (x : stage A 2) :
    difference A (form A 1 x) =
      Algebra.Extension.Cotangent.mk ((face A (0 : Fin 2)).subToKer (face A (1 : Fin 2)) x) :=
  Hom.sub_one_tmul _ _ _

/-- Restriction to the actual normalized one-forms in the cotangent complex. -/
def toRelation : (full A).X 1 →ₗ[A] (presentation A 0).Cotangent :=
  (difference A).comp (incl (forms A) 1).hom

/-- Compatibility with the differential of the conormal complex. -/
theorem toRelation_d (x : (full A).X 1) :
    (presentation A 0).cotangentComplex (toRelation A x) =
      incl (forms A) 0 ((full A).d 1 0 x) := by
  let y := incl (forms A) 1 x
  have h : (forms A).δ (1 : Fin 2) y = 0 :=
    (incl_range (forms A) 0 y).mp ⟨x, rfl⟩ 0
  have he := DFunLike.congr_fun
    (CotangentSpace.map_sub_map (face A (0 : Fin 2)) (face A (1 : Fin 2))) y
  change (forms A).δ (0 : Fin 2) y - (forms A).δ (1 : Fin 2) y =
    (presentation A 0).cotangentComplex (toRelation A x) at he
  rw [h, sub_zero] at he
  exact he.symm.trans (ConcreteCategory.congr_hom (incl_d (forms A) 0) x).symm

end SHIGURE.Cotangent
