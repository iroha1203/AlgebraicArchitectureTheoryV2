import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafDescent

/-! # Zariski descent and recovery of the original local arithmetic models -/

universe u v
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Pseudofunctor SchemeDescent RealizationFamilies

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {sig : Signature.{u}}
  [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I J : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) (c : R →+* Γ(X, ⊤))
  (L : J → ArithmeticEquation R sig)

/-- Read a Zariski cover as the fppf family with exactly the same members and maps. -/
def arithmeticOpenFamily (opens : Scheme.OpenCover.{v} X) : FppfCover.{u,v} X :=
  opens.changeProp (fun i => by
    letI : IsOpenImmersion (opens.f i) := opens.map_prop i
    exact ⟨inferInstanceAs (Flat (opens.f i)),
      inferInstanceAs (LocallyOfFinitePresentation (opens.f i))⟩)

/-- For an open cover, the local condition uses the original open immersions. -/
theorem arithmeticOpenFamily_iff (opens : Scheme.OpenCover.{v} X)
    (D : (sheafPolynomialModelsPseudofunctor (equationTheory E) rank d).DescentData opens.f) :
    arithmeticLocalProperty E rank d c L (arithmeticOpenFamily opens) D ↔
      ∀ i, arithmeticModelProperty E rank d ((opens.f i).appTop.hom.comp c) L (D.obj i) := Iff.rfl

/-- Proposition 7.9(3) for the original Zariski descent data and all compatible arrows. -/
def arithmeticZariskiEquivalence (opens : Scheme.OpenCover.{v} X) :
    (arithmeticModelProperty E rank d c L).FullSubcategory ≌
      (arithmeticLocalProperty E rank d c L (arithmeticOpenFamily opens)).FullSubcategory :=
  arithmeticDescentEquivalence E rank d c L (arithmeticOpenFamily opens)

/-- The Zariski equivalence uses each given open restriction on every linear state arrow. -/
theorem arithmeticZariskiEquivalence_map (opens : Scheme.OpenCover.{v} X)
    {A B : (arithmeticModelProperty E rank d c L).FullSubcategory}
    (H : A ⟶ B) (i : opens.I₀) :
    (((arithmeticZariskiEquivalence E rank d c L opens).functor.map H).hom.hom i) =
      H.hom.pullback (opens.f i) := rfl

end SHIGURE.PolynomialRealizations
