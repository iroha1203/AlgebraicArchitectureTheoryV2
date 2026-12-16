import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverGluing
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSheafDescent

/-!
# Arithmetic polynomial Laws on all base changes (Theorem 10.3)

## Implementation notes

As in Proposition 7.9, impose a family of scalar polynomial Laws by a
full subcategory. This keeps every original linear arrow and tests each
scalar through its actual image on the given patch.
-/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent PolynomialRealizations RealizationFamilies
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  {R : Type u} [CommRing R] {J : Type u} (c : R →+* Γ(X, ⊤))
  (L : J → ArithmeticEquation R sig)

/-- Read the arithmetic Laws using the original models on actual pairs. -/
def localLaws : ObjectProperty (Data E rank d cover) :=
  fun D => ∀ i, arithmeticModelProperty E rank d ((cover.f i).appTop.hom.comp c) L (D.obj i)

/-- All arithmetic equations can be tested and reflected on the cover. -/
theorem arithmetic_iff (A : SheafPolynomialModel X (equationTheory E) rank d) :
    arithmeticModelProperty E rank d c L A ↔
      localLaws E rank d cover c L ((comparison E rank d cover).obj A) :=
  arithmeticModelProperty_iff E rank d c L cover A

/-- The effective model satisfies precisely the local arithmetic Laws.
Neither the coefficient ring nor the affine tests are required to be fields. -/
theorem global_iff (D : Data E rank d cover) :
    arithmeticModelProperty E rank d c L (global E rank d cover D) ↔
      localLaws E rank d cover c L D := by
  refine ⟨?_, polynomialDescendedModel_arithmetic E rank d c L cover
    ((CoeffPairs.extend _ _).obj D)⟩
  intro h i j
  have hj := (arithmetic_iff E rank d cover c L _).mp h i j
  exact (SheafPolynomialModel.satisfiesLaw_iff_iso
    (polynomialDescendedLocalModelIso E rank d cover ((CoeffPairs.extend _ _).obj D) i)
    ((cover.f i).appTop.hom.comp c) (L j).2.2).mp hj

/-- Restrict a model satisfying the entire family of Laws. -/
def arithmetic :
    (arithmeticModelProperty E rank d c L).FullSubcategory ⥤
      (localLaws E rank d cover c L).FullSubcategory :=
  (localLaws E rank d cover c L).lift
    ((arithmeticModelProperty E rank d c L).ι ⋙ comparison E rank d cover)
    (fun A => (arithmetic_iff E rank d cover c L A.obj).mp A.property)

/-- Imposing the scalar Laws preserves the whole comparison equivalence. -/
instance arithmeticIsEquivalence : (arithmetic E rank d cover c L).IsEquivalence where
  faithful := ⟨by
    intro A B g h e
    apply ObjectProperty.hom_ext
    exact (comparison E rank d cover).map_injective
      (congrArg (fun t => t.hom) e)⟩
  full := ⟨by
    intro A B m
    refine ⟨ObjectProperty.homMk ((homEquiv E rank d cover A.obj B.obj).symm m.hom), ?_⟩
    exact ObjectProperty.hom_ext _ ((homEquiv E rank d cover A.obj B.obj).apply_symm_apply m.hom)⟩
  essSurj := ⟨fun D => ⟨⟨global E rank d cover D.obj,
    (global_iff E rank d cover c L D.obj).mpr D.property⟩,
    ⟨ObjectProperty.isoMk _ (effective E rank d cover D.obj)⟩⟩⟩

end SHIGURE.PolyCover
