import Formal.SHIGURE.Part4.DoubleDescent.PolyCoverComparison
import Formal.SHIGURE.Part4.DoubleDescent.CoeffPairsMaps

/-! # Recover the prescribed operations and linear maps of Theorem 10.3 -/

noncomputable section
namespace SHIGURE.PolyCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SchemeDescent PolynomialRealizations RealizationFamilies
universe u v
variable {sig : Signature.{u}} [IsEmpty sig.Rel] [IsEmpty sig.Partial] {I : Type u}
  (E : I → ActualPolynomialEquation sig) (rank : sig.SortType → ℕ)
  (d : SheafPolynomialDegreeBounds sig) {X : Scheme.{u}} (cover : FppfCover.{u,v} X)
  (D : Data E rank d cover)

/-- The actual polynomial model constructed in Proposition 7.9,
using the given pairwise isomorphisms to compare all test objects. -/
def global : SheafPolynomialModel X (equationTheory E) rank d :=
  polynomialDescendedModel E rank d cover ((CoeffPairs.extend _ _).obj D)

/-- The prescribed pairwise datum is recovered using the original
model isomorphisms of Proposition 7.9. -/
def effective : (comparison E rank d cover).obj (global E rank d cover D) ≅ D :=
  (CoeffPairs.evaluate (models E rank d) cover.f).mapIso
    (polynomialDescendedComparisonIso E rank d cover ((CoeffPairs.extend _ _).obj D)) ≪≫
    CoeffPairs.restore D

/-- The isomorphism on the original chart has the original linear
carrier identification on each sort. -/
theorem effective_onSort (i : cover.I₀) (s : sig.SortType) :
    ((effective E rank d cover D).hom.hom.hom i).onSort s =
      (polynomialDescendedLocalCarrierIso E rank d cover
        ((CoeffPairs.extend _ _).obj D) i s).hom := by
  let e := polynomialDescendedComparisonIso E rank d cover ((CoeffPairs.extend _ _).obj D)
  change (e.hom.hom i ≫ 𝟙 _).onSort s = _
  rw [Category.comp_id]
  exact polynomialDescendedComparisonIso_onSort E rank d cover _ i s

variable {D} {B : Data E rank d cover} (h : D ⟶ B)

/-- Transport the prescribed family to the comparison objects using
their specified local identifications, then take its unique preimage. -/
def globalMap : global E rank d cover D ⟶ global E rank d cover B :=
  (homEquiv E rank d cover _ _).symm
    ((effective E rank d cover D).hom ≫ h ≫ (effective E rank d cover B).inv)

/-- Every original state morphism is recovered along the same identifications. -/
theorem globalMap_square :
    (comparison E rank d cover).map (globalMap E rank d cover h) ≫
        (effective E rank d cover B).hom = (effective E rank d cover D).hom ≫ h := by
  have he : (comparison E rank d cover).map (globalMap E rank d cover h) =
      (effective E rank d cover D).hom ≫ h ≫ (effective E rank d cover B).inv :=
    (homEquiv E rank d cover _ _).apply_symm_apply _
  rw [he, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Pullback returns the original morphism on the specified local models. -/
theorem globalMap_app (i : cover.I₀) :
    (globalMap E rank d cover h).pullback (cover.f i) ≫ (effective E rank d cover B).hom.hom.hom i =
      (effective E rank d cover D).hom.hom.hom i ≫ h.hom.hom i :=
  congrArg (fun k => ((CoeffPairs.extend (models E rank d) cover.f).map k).hom i)
    (globalMap_square E rank d cover h)

end SHIGURE.PolyCover
