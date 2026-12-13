import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFreeFamily

/-! # Comparisons of the free scalar-Law family in Setting 7.1

The inclusion into the natural model category reads all five comparisons
on the original objects. The scalar triangle leaves identities and composites
unchanged under the forgetful functor, so both coefficient transports disappear.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheory

open CategoryTheory SemanticChanges Opposite

variable {k : Type u} [CommRing k]

/-- The coefficient unit of the free family is the original unit on each admitted model. -/
theorem freeFamily_coefficientUnit (R : Under (CommRingCat.of k)) (T : ArithmeticTheory k)
    (A : (T.free R.hom.hom).FullSubcategory) :
    (T.free R.hom.hom).ι.map (((freeFamily k).coefficientUnit R T).hom.app A) =
      (polynomialCoefficientFamily.coefficientUnit R.right T.theory).hom.app A.obj :=
  Category.id_comp ((polynomialCoefficientFamily.coefficientUnit R.right T.theory).hom.app A.obj)

/-- Two scalar changes compose with the same comparison as on all natural models. -/
theorem freeFamily_coefficientComposition {R S U : Under (CommRingCat.of k)}
    (b : R ⟶ S) (c : S ⟶ U) (T : ArithmeticTheory k)
    (A : (T.free R.hom.hom).FullSubcategory) :
    (T.free U.hom.hom).ι.map (((freeFamily k).coefficientComposition b c T).hom.app A) =
      (polynomialCoefficientFamily.coefficientComposition b.right c.right T.theory).hom.app A.obj :=
  Category.comp_id
    ((polynomialCoefficientFamily.coefficientComposition b.right c.right T.theory).hom.app A.obj)

/-- Forgetting the scalar Laws reads the original identity-interpretation comparison. -/
theorem freeFamily_theoryUnit (R : Under (CommRingCat.of k)) (T : ArithmeticTheory k)
    (A : (T.free R.hom.hom).FullSubcategory) :
    (T.free R.hom.hom).ι.map (((freeFamily k).theoryUnit R T).hom.app A) =
      (polynomialCoefficientFamily.theoryUnit R.right T.theory).hom.app A.obj := by
  have h : (freeFamily k).theoryUnit R T =
      eqToIso (congrArg Cat.Hom.toFunctor ((freeRows k).pull_id R (op T))).symm :=
    (freeRows k).readUnit free_unit_natural free_comp_natural R T
  rw [h, polynomialCoefficientFamily_theoryUnit]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map]

/-- Composition uses the original quotient arrows, including at models of the added Laws. -/
theorem freeFamily_theoryComposition (R : Under (CommRingCat.of k)) {T W V : ArithmeticTheory k}
    (i : T ⟶ W) (j : W ⟶ V) (A : (V.free R.hom.hom).FullSubcategory) :
    (T.free R.hom.hom).ι.map (((freeFamily k).theoryComposition R i j).hom.app A) =
      (polynomialCoefficientFamily.theoryComposition R.right i.val j.val).hom.app A.obj := by
  have h : (freeFamily k).theoryComposition R i j =
      eqToIso (congrArg Cat.Hom.toFunctor ((freeRows k).pull_comp R j.op i.op)).symm :=
    (freeRows k).readComp free_unit_natural free_comp_natural R i j
  rw [h, polynomialCoefficientFamily_theoryComposition]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map]

/-- The interchange of Proposition 7.9(4) restricts on every permitted quotient arrow. -/
theorem freeFamily_interchange {R S : Under (CommRingCat.of k)} (b : R ⟶ S)
    {T W : ArithmeticTheory k} (i : T ⟶ W) (A : (W.free R.hom.hom).FullSubcategory) :
    (T.free S.hom.hom).ι.map (((freeFamily k).interchange b i).hom.app A) =
      (polynomialCoefficientFamily.interchange b.right i.val).hom.app A.obj := by
  have e : polynomialCoefficientFamily.interchange b.right i.val =
      eqToIso (congrArg Cat.Hom.toFunctor (polynomialRows.square b.right i.val.op)) :=
    polynomialRows.readInterchange polynomial_unit_natural polynomial_comp_natural b.right i.val
  have h : (freeFamily k).interchange b i =
      eqToIso (congrArg Cat.Hom.toFunctor ((freeRows k).square b i.op)) :=
    (freeRows k).readInterchange free_unit_natural free_comp_natural b i
  rw [h, e]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map]

end SHIGURE.PolynomialRealizations.ArithmeticTheory
