import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticIdeal
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialEffectiveDescent

/-! # Effective descent of locally free models with Chapter 6 Laws

The Law predicates restrict only objects. We keep every morphism of the
existing descent category. The inverse uses the actual descended model
and its local comparisons to the original data.
-/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor SchemeDescent RealizationFamilies

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I J : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) (c : R →+* Γ(X, ⊤))
  (L : J → ArithmeticEquation R sig)

/-- Test the arithmetic Laws directly on a locally free polynomial model. -/
def arithmeticModelProperty : ObjectProperty (SheafPolynomialModel X (equationTheory E) rank d) :=
  fun A => ∀ j, A.str.SatisfiesLaw c (L j).2.2

variable (cover : FppfCover.{u,v} X)

/-- Test every member of the descent datum with its own pulled scalar map. -/
def arithmeticLocalProperty :
    ObjectProperty (FppfPolynomialDescentData (equationTheory E) rank d cover) :=
  fun D => ∀ i, arithmeticModelProperty E rank d ((cover.f i).appTop.hom.comp c) L (D.obj i)

/-- Proposition 7.9(3) detects every Law after pullback along the given cover. -/
theorem arithmeticModelProperty_iff (A : SheafPolynomialModel X (equationTheory E) rank d) :
    arithmeticModelProperty E rank d c L A ↔
      arithmeticLocalProperty E rank d c L cover
        ((fppfPolynomialComparison (equationTheory E) rank d cover).obj A) := by
  have test (j : J) := A.str.satisfiesLaw_iff_cover c cover (L j).2.2
    (A.carrierRank (L j).2.1).1.quasiCoherent
  exact ⟨fun h i j => (test j).mp (h j) i, fun h j => (test j).mpr fun i => h i j⟩

/-- The original recovered model satisfies all arithmetic Laws of the local inputs. -/
theorem polynomialDescendedModel_arithmetic
    (D : FppfPolynomialDescentData (equationTheory E) rank d cover)
    (h : arithmeticLocalProperty E rank d c L cover D) :
    arithmeticModelProperty E rank d c L (polynomialDescendedModel E rank d cover D) := by
  apply (arithmeticModelProperty_iff E rank d c L cover _).mpr
  intro i j
  exact (SheafPolynomialModel.satisfiesLaw_iff_iso
    (polynomialDescendedLocalModelIso E rank d cover D i) ((cover.f i).appTop.hom.comp c)
      (L j).2.2).mpr (h i j)

/-- Retain the complete original descent comparison on the two full subcategories. -/
def arithmeticDescentFunctor :
    (arithmeticModelProperty E rank d c L).FullSubcategory ⥤
      (arithmeticLocalProperty E rank d c L cover).FullSubcategory :=
  (arithmeticLocalProperty E rank d c L cover).lift
    ((arithmeticModelProperty E rank d c L).ι ⋙
      fppfPolynomialComparison (equationTheory E) rank d cover)
    fun A => (arithmeticModelProperty_iff E rank d c L cover A.obj).mp A.property

/-- Proposition 7.9(3) for the entire category, including noninvertible linear maps. -/
def arithmeticDescentEquivalence :
    (arithmeticModelProperty E rank d c L).FullSubcategory ≌
      (arithmeticLocalProperty E rank d c L cover).FullSubcategory := by
  letI := fppfPolynomialComparison_isEquivalence E rank d cover
  letI : (arithmeticDescentFunctor E rank d c L cover).IsEquivalence :=
    { faithful := by unfold arithmeticDescentFunctor; infer_instance
      full := by unfold arithmeticDescentFunctor; infer_instance
      essSurj := ⟨fun D => ⟨⟨polynomialDescendedModel E rank d cover D.obj,
        polynomialDescendedModel_arithmetic E rank d c L cover D.obj D.property⟩,
        ⟨ObjectProperty.isoMk _ (polynomialDescendedComparisonIso E rank d cover D.obj)⟩⟩⟩ }
  exact (arithmeticDescentFunctor E rank d c L cover).asEquivalence

/-- Every component of a global linear map is its original sheaf pullback. -/
theorem arithmeticDescentEquivalence_map
    {A B : (arithmeticModelProperty E rank d c L).FullSubcategory}
    (H : A ⟶ B) (i : cover.I₀) :
    (((arithmeticDescentEquivalence E rank d c L cover).functor.map H).hom.hom i) =
      H.hom.pullback (cover.f i) := rfl

end SHIGURE.PolynomialRealizations
