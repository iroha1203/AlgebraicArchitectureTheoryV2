import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSchemeFamily

/-! # The original comparison maps on models with scalar Laws

The five comparisons of Setting 7.1 are read through the full inclusions.
The scheme comparisons use the canonical maps of module sheaves. The
interpretation and interchange squares use equality of the original
functors, with the corresponding equalities on lawful objects.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheory

open AlgebraicGeometry CategoryTheory Opposite SemanticChanges
open LocallyFreePolynomialModels (schemeCoefficientFamily
  schemeCoefficientFamily_theoryUnit schemeCoefficientFamily_theoryComposition
  schemeCoefficientFamily_interchange)

variable {k : Type u} [CommRing k] {X Y Z : (Over (Spec (CommRingCat.of k)))ᵒᵖ}
  {S T U : ArithmeticTheory k}

/-- The coefficient unit in Setting 7.1 keeps the native module identity comparison. -/
theorem schemeFamily_coefficientUnit_hom (A : T.SchemeModels X) :
    (T.localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι.map
        (((schemeFamily k).coefficientUnit X T).hom.app A) =
      A.obj.pullbackIdIso.hom :=
  Category.id_comp A.obj.pullbackIdIso.hom

/-- The coefficient compositor keeps the original two-stage module pullback comparison. -/
theorem schemeFamily_coefficientComposition_hom (f : X ⟶ Y) (g : Y ⟶ Z) (A : T.SchemeModels X) :
    (T.localModels (X := Z.unop.left) (specGlobalHom Z.unop.hom).hom).ι.map
        (((schemeFamily k).coefficientComposition f g T).hom.app A) =
      (A.obj.pullbackCompIso f.unop.left g.unop.left).hom :=
  Category.comp_id (A.obj.pullbackCompIso f.unop.left g.unop.left).hom

/-- Forgetting scalar satisfaction recovers the original theory unit of Setting 7.1. -/
theorem schemeFamily_theoryUnit_hom (A : T.SchemeModels X) :
    (T.localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι.map
        (((schemeFamily k).theoryUnit X T).hom.app A) =
      (schemeCoefficientFamily.theoryUnit (op X.unop.left) T.theory).hom.app A.obj := by
  rw [schemeFamily_theoryUnit, schemeCoefficientFamily_theoryUnit]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map]

/-- The compositor for two allowed theory arrows acts by the original quotient comparison. -/
theorem schemeFamily_theoryComposition_hom (i : S ⟶ T) (j : T ⟶ U) (A : U.SchemeModels X) :
    (S.localModels (X := X.unop.left) (specGlobalHom X.unop.hom).hom).ι.map
        (((schemeFamily k).theoryComposition X i j).hom.app A) =
      (schemeCoefficientFamily.theoryComposition (op X.unop.left) i.val j.val).hom.app A.obj := by
  rw [schemeFamily_theoryComposition, schemeCoefficientFamily_theoryComposition]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map]

/-- Interchange on each lawful model is the original scheme and interpretation square. -/
theorem schemeFamily_interchange_hom (f : X ⟶ Y) (i : S ⟶ T) (A : T.SchemeModels X) :
    (S.localModels (X := Y.unop.left) (specGlobalHom Y.unop.hom).hom).ι.map
        (((schemeFamily k).interchange f i).hom.app A) =
      (schemeCoefficientFamily.interchange f.unop.left.op i.val).hom.app A.obj := by
  rw [schemeFamily_interchange, schemeCoefficientFamily_interchange]
  simp only [eqToIso.hom, eqToHom_app, eqToHom_map]

end SHIGURE.PolynomialRealizations.ArithmeticTheory
