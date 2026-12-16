import Formal.SHIGURE.Part4.DoubleDescent.PolyExchangeMaps

/-! # Coefficient coherence of the polynomial exchange in Theorem 10.6

## Implementation notes

The two paths in Definition 10.4 use the Chapter 7 pullback comparisons
on models of the prescribed ranks and degree bounds. Treating pullback
as strict would omit these maps. We compare the paths at each retained
sort, where the exchange fixes the bundle and the same module comparison
remains on both sides.
-/

noncomputable section
namespace SHIGURE.PolyBridge
open AlgebraicGeometry CategoryTheory PolynomialRealizations PolySupport

universe u
variable {S T W : Scheme.{u}} {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
  [IsEmpty P.signature.Rel] [IsEmpty P.signature.Partial]
  {r : P.signature.SortType → ℕ} {b : SheafPolynomialDegreeBounds P.signature}

/-- Unit law for `exchangeAt` in §10.3. For any inclusion of declaration contexts
in the total polynomial fragment, the restricted unit recovers the unit of the reduct. -/
theorem exchangeAt_pullbackId (h : V ≤ U) (A : Whole r b S U) :
    (exchangeAt (𝟙 S) h A).hom ≫ (restriction r b S h).map A.pullbackIdIso.hom =
      (reduct h A).pullbackIdIso.hom := by
  apply SheafPolynomialHom.ext
  funext s
  change (exchangeAt (𝟙 S) h A).hom.onSort s ≫
      ((restriction r b S h).map A.pullbackIdIso.hom).onSort s =
    (reduct h A).pullbackIdIso.hom.onSort s
  erw [exchangeAt_hom, Category.id_comp, restriction_map]
  rfl

/-- Composition law for `exchangeAt` in §10.3. For two composable scheme maps
and a declaration inclusion in the total polynomial fragment, exchanging each
pullback separately agrees with exchanging their composite via the Chapter 7 comparisons. -/
theorem exchangeAt_pullbackComp (f : T ⟶ S) (g : W ⟶ T) (h : V ≤ U) (A : Whole r b S U) :
    (sheafPolynomialModelPullback g).map (exchangeAt f h A).hom ≫
      (exchangeAt g h (A.pullback f)).hom ≫
      (restriction r b W h).map (A.pullbackCompIso f g).hom =
    ((reduct h A).pullbackCompIso f g).hom ≫ (exchangeAt (g ≫ f) h A).hom := by
  apply SheafPolynomialHom.ext
  funext s
  change (Scheme.Modules.pullback g).map ((exchangeAt f h A).hom.onSort s) ≫
      (exchangeAt g h (A.pullback f)).hom.onSort s ≫
      ((restriction r b W h).map (A.pullbackCompIso f g).hom).onSort s =
    ((reduct h A).pullbackCompIso f g).hom.onSort s ≫ (exchangeAt (g ≫ f) h A).hom.onSort s
  erw [exchangeAt_hom, exchangeAt_hom, exchangeAt_hom, (Scheme.Modules.pullback g).map_id,
    Category.id_comp, Category.id_comp, Category.comp_id, restriction_map]
  rfl

end SHIGURE.PolyBridge
