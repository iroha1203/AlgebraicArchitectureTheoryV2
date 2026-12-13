import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticTheory
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticBaseRows
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticFullRows
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.NaturalCoefficientFamily
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticCoefficientTransport
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! # Free polynomial models with scalar Laws in Setting 7.1

## Implementation notes

Working under the ground ring keeps the scalar map of Definition 6.1 in
the coefficient object. Forgetting that map would lose the compatibility
needed to transport a scalar Law. We restrict the original rows to full
subcategories so Proposition 7.9(4) acts on all natural linear arrows and
inherits the original units, compositors and interchange.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTheory

open CategoryTheory SemanticChanges

variable {k : Type u} [CommRing k]

/-- Proposition 7.9(4) transports each Law using the commuting scalar triangle. -/
theorem free_coefficientChange {R S : Under (CommRingCat.of k)} (b : R ⟶ S)
    (T : ArithmeticTheory k) {A : NaturalModels R.right T.theory.obj} (h : T.free R.hom.hom A) :
    T.free S.hom.hom ((NaturalModels.coefficientChange T.theory.obj b.right.hom).obj A) := by
  rw [← Under.w b, CommRingCat.hom_comp]
  exact fun j => A.2.val.satisfiesLaw_baseChange R.hom.hom b.right.hom (T.law j).2.2 (h j)

/-- The ambient rows over the ground ring, retaining the underlying quotient arrows. -/
private def freeAmbient (k : Type u) [CommRing k] :=
  (polynomialRows.baseRows (Under.forget (CommRingCat.of k))).reindex (forget (k := k)).op

/-- Impose the specified Laws on the independent models in each ambient fiber. -/
private def freeProperty (T : (ArithmeticTheory k)ᵒᵖ) :
    ((freeAmbient k).coeff T).ObjectProperty where
  prop R := T.unop.free R.as.hom.hom

/-- The scalar triangle supplies the closure needed by the coefficient pseudofunctor. -/
local instance freeProperty_closed (T : (ArithmeticTheory k)ᵒᵖ) :
    (freeProperty T).IsClosedUnderMapObj where
  map_obj := by
    rintro ⟨R⟩ ⟨S⟩ A h ⟨b⟩
    exact free_coefficientChange b T.unop (A := A) h

/-- The first clause of permission gives closure for the existing quotient pullback. -/
private theorem free_pull_closed (R : Under (CommRingCat.of k)) {X Y : (ArithmeticTheory k)ᵒᵖ}
    (i : X ⟶ Y) (A : (freeProperty X).Obj (.mk R)) :
    (freeProperty Y).prop (.mk R) (((freeAmbient k).pull R i).toFunctor.obj A.obj) :=
  i.unop.property.1 R.right R.hom.hom A.obj A.property

/-- Restrict both axes of Setting 7.1 to free models of the specified scalar Laws. -/
def freeRows (k : Type u) [CommRing k] :=
  (freeAmbient k).fullRows freeProperty free_pull_closed

/-- The original unit square restricts along both forgetful functors and the full inclusions. -/
theorem free_unit_natural (R : Under (CommRingCat.of k)) : (freeRows k).UnitNatural R :=
  (freeAmbient k).fullRows_unitNatural freeProperty free_pull_closed
    ((polynomialRows.baseRows (Under.forget (CommRingCat.of k))).reindex_unitNatural
      (forget (k := k)).op
      (polynomialRows.baseRows_unitNatural (Under.forget (CommRingCat.of k)) polynomial_unit_natural)) R

/-- The original compositor square restricts along the same three operations. -/
theorem free_comp_natural {R S U : Under (CommRingCat.of k)} (b : R ⟶ S) (c : S ⟶ U) :
    (freeRows k).CompNatural b c :=
  (freeAmbient k).fullRows_compNatural freeProperty free_pull_closed
    ((polynomialRows.baseRows (Under.forget (CommRingCat.of k))).reindex_compNatural
      (forget (k := k)).op
      (polynomialRows.baseRows_compNatural (Under.forget (CommRingCat.of k)) polynomial_comp_natural)) b c

/-- Setting 7.1 on free models satisfying all the scalar Laws, with arbitrary coefficient
changes over the ground ring and every permitted interpretation class. -/
def freeFamily (k : Type u) [CommRing k] :
    CoefficientTheoryFamily (Under (CommRingCat.of k)) (ArithmeticTheory k) :=
  (freeRows k).assemble free_unit_natural free_comp_natural

/-- The fiber keeps every natural linear map between models of the specified Laws. -/
theorem freeFamily_fiber (R : Under (CommRingCat.of k)) (T : ArithmeticTheory k) :
    (freeFamily k).fiber R T = Cat.of (T.free R.hom.hom).FullSubcategory := rfl

/-- The object underlying a restricted theory pullback is the original quotient pullback. -/
theorem freeFamily_theoryPullback_obj (R : Under (CommRingCat.of k)) {T W : ArithmeticTheory k}
    (i : T ⟶ W) (A : (W.free R.hom.hom).FullSubcategory) :
    (T.free R.hom.hom).ι.obj (((freeFamily k).theoryPullback R i).obj A) =
      (PolynomialTheory.modelPullback (R := R.right) i.val).obj A.obj := rfl

/-- The restricted theory pullback reuses the original image of every natural linear map. -/
theorem freeFamily_theoryPullback_map (R : Under (CommRingCat.of k)) {T W : ArithmeticTheory k}
    (i : T ⟶ W) {A B : (W.free R.hom.hom).FullSubcategory} (f : A ⟶ B) :
    (T.free R.hom.hom).ι.map (((freeFamily k).theoryPullback R i).map f) =
      (PolynomialTheory.modelPullback (R := R.right) i.val).map f.hom := rfl

/-- On a permitted representative the whole functor reads the original typed substitution. -/
theorem freeFamily_theoryPullback_representative (R : Under (CommRingCat.of k))
    {T W : ArithmeticTheory k} (i : Interpretation T.theory.obj W.theory.obj)
    (h : Permitted (S := T) (T := W) (ObjectProperty.homMk (Theory.ofInterpretation i))) :
    (freeFamily k).theoryPullback R
        (⟨ObjectProperty.homMk (Theory.ofInterpretation i), h⟩ : T ⟶ W) ⋙ (T.free R.hom.hom).ι =
      (W.free R.hom.hom).ι ⋙ interpretationPullbackFunctor i := rfl

/-- Coefficient change restricts each whole natural model to target algebras. -/
theorem freeFamily_coefficientChange_obj {R S : Under (CommRingCat.of k)} (b : R ⟶ S)
    (T : ArithmeticTheory k) (A : (T.free R.hom.hom).FullSubcategory) :
    (T.free S.hom.hom).ι.obj (((freeFamily k).coefficientChange b T).obj A) =
      (NaturalModels.coefficientChange T.theory.obj b.right.hom).obj A.obj := rfl

/-- The same coefficient change acts on all semantic arrows by the native functor. -/
theorem freeFamily_coefficientChange_map {R S : Under (CommRingCat.of k)} (b : R ⟶ S)
    (T : ArithmeticTheory k) {A B : (T.free R.hom.hom).FullSubcategory} (f : A ⟶ B) :
    (T.free S.hom.hom).ι.map (((freeFamily k).coefficientChange b T).map f) =
      (NaturalModels.coefficientChange T.theory.obj b.right.hom).map f.hom := rfl

end SHIGURE.PolynomialRealizations.ArithmeticTheory
