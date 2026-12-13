import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticNaturalTranslation
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticIdeal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.PolynomialTheorySemantics

/-! # Polynomial theories with the scalar Laws of Definition 6.1

The objects specify independent families of Laws. An allowed arrow of
Setting 7.1 is an original theory arrow whose pullback respects them in
both model categories. The representative test below computes this
condition on the target alone, by substituting the original typed terms.
No comparison, coherence cell or choice of representative is extra data.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory

/-- An ordinary polynomial theory and a family of extra equations in its own sorts. -/
structure ArithmeticTheory (k : Type u) where
  theory : PolynomialTheory.{u}
  index : Type u
  law : index → ArithmeticEquation k theory.obj.signature

namespace ArithmeticTheory

variable {k : Type u} [CommRing k] (T : ArithmeticTheory k)

/-- The free models satisfying every specified equation on every test algebra. -/
def free {R : Type u} [CommRing R] (c : k →+* R) :
    ObjectProperty (NaturalModels R T.theory.obj) :=
  fun A => ∀ j, A.2.val.satisfiesLaw c (T.law j).2.2

/-- The locally free models satisfying every specified equation on every test scheme. -/
def localModels {X : Scheme.{u}} (c : k →+* Γ(X, ⊤)) :
    ObjectProperty (LocallyFreePolynomialModels X T.theory.obj) :=
  fun A => ∀ j, A.str.SatisfiesLaw c (T.law j).2.2

variable {T} {S U : ArithmeticTheory k}

/-- The permitted quotient arrows preserve the two independent model conditions. -/
def Permitted (i : S.theory ⟶ T.theory) : Prop :=
  (∀ (R : Type u) [CommRing R] (c : k →+* R) (A : NaturalModels R T.theory.obj),
    T.free c A → S.free c ((PolynomialTheory.modelPullback i).obj A)) ∧
  (∀ (X : Scheme.{u}) (c : k →+* Γ(X, ⊤)) (A : LocallyFreePolynomialModels X T.theory.obj),
    T.localModels (X := X) c A → S.localModels (X := X) c
      ((LocallyFreePolynomialModels.PolynomialTheory.modelPullback i).obj A))

/-- The laws of a representative are computed entirely on the original target models. -/
theorem permitted_iff (i : Interpretation S.theory.obj T.theory.obj) :
    Permitted (S := S) (T := T) (ObjectProperty.homMk (Theory.ofInterpretation i)) ↔
      (∀ (R : Type u) [CommRing R] (c : k →+* R) (A : NaturalModels R T.theory.obj),
        T.free c A → ∀ j, A.2.val.satisfiesLaw c (translateArithmeticLaw i (S.law j).2.2)) ∧
      (∀ (X : Scheme.{u}) (c : k →+* Γ(X, ⊤)) (A : LocallyFreePolynomialModels X T.theory.obj),
        T.localModels (X := X) c A → ∀ j,
          A.str.SatisfiesLaw c (translateArithmeticLaw i (S.law j).2.2)) := by
  constructor
  · intro h
    exact ⟨fun R _ c A a j => (A.2.satisfiesLaw_interpretation_iff i c _).mp (h.1 R c A a j),
      fun X c A a j => (A.satisfiesLaw_interpretation_iff i c _).mp (h.2 X c A a j)⟩
  · intro h
    exact ⟨fun R _ c A a j => (A.2.satisfiesLaw_interpretation_iff i c _).mpr (h.1 R c A a j),
      fun X c A a j => (A.satisfiesLaw_interpretation_iff i c _).mpr (h.2 X c A a j)⟩

/-- Setting 7.1 identity criterion. Identity pullback on both algebra and locally free models
preserves an arbitrary chosen family of arithmetic Laws. -/
theorem permitted_id (T : ArithmeticTheory k) : Permitted (S := T) (T := T) (𝟙 T.theory) := by
  constructor
  · intro R _ c A a
    rw [PolynomialTheory.modelPullback_id]
    exact a
  · intro X c A a
    rw [LocallyFreePolynomialModels.PolynomialTheory.modelPullback_id]
    exact a

/-- Closure is inherited from the existing functor equalities on all models. -/
theorem permitted_comp {i : S.theory ⟶ T.theory} {j : T.theory ⟶ U.theory}
    (hi : Permitted (S := S) (T := T) i) (hj : Permitted (S := T) (T := U) j) :
    Permitted (S := S) (T := U) (i ≫ j) := by
  constructor
  · intro R _ c A a
    rw [PolynomialTheory.modelPullback_comp]
    exact hi.1 R c _ (hj.1 R c A a)
  · intro X c A a
    rw [LocallyFreePolynomialModels.PolynomialTheory.modelPullback_comp]
    exact hi.2 X c _ (hj.2 X c A a)

/-- Theory morphisms retain the original quotient and add only a property. -/
instance category : Category (ArithmeticTheory k) where
  Hom S T := {i : S.theory ⟶ T.theory // Permitted (S := S) (T := T) i}
  id T := ⟨𝟙 T.theory, permitted_id T⟩
  comp i j := ⟨i.val ≫ j.val, permitted_comp i.property j.property⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Forget the scalar equations while retaining each underlying interpretation. -/
def forget : ArithmeticTheory k ⥤ PolynomialTheory.{u} where
  obj T := T.theory
  map i := i.val
  map_id _ := rfl
  map_comp _ _ := rfl

end ArithmeticTheory
end SHIGURE.PolynomialRealizations
