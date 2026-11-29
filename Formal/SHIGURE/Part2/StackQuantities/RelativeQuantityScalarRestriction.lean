import Formal.SHIGURE.Part2.StackQuantities.RelativeQuantityScalarEvaluation
import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityModels

/-! # Restriction of the actual scalar quantity map

The original per-quantity restriction is compatible with the constructed
quantity coproduct transition. The proof first computes the ordinary
coproduct comparison and then inserts the original quantity-type isomorphisms.
-/

noncomputable section
namespace SHIGURE.StackQuantities.ResidualScalarEvaluation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SchemeDescent
open CategoryTheory.Pseudofunctor
universe u

/-- Original component isomorphisms determine the scalar restriction square for an arbitrary coproduct comparison. -/
private theorem coproduct_scalar_restriction {C D : Type*} [Category C] [Category D]
    {J : Type u} (F : C ⥤ D) (A : J → C) (A' : J → D)
    [HasCoproduct A] [HasCoproduct A'] [HasCoproduct fun j => F.obj (A j)]
    [IsIso (sigmaComparison F A)] (e : ∀ j, F.obj (A j) ≅ A' j)
    {N : C} {N' : D} (v : F.obj N ⟶ N') (q : ∀ j, A j ⟶ N) :
    (inv (sigmaComparison F A) ≫ Limits.Sigma.map (fun j => (e j).hom)) ≫
        Limits.Sigma.desc (fun j => (e j).inv ≫ F.map (q j) ≫ v) =
      F.map (Limits.Sigma.desc q) ≫ v := by
  apply (cancel_epi (sigmaComparison F A)).1
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  apply Limits.Sigma.hom_ext
  intro j
  rw [Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_desc, Iso.hom_inv_id_assoc,
    ι_comp_sigmaComparison_assoc, ← F.map_comp_assoc, Limits.Sigma.ι_desc]

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)
  (atlas : CommonSplittingAtlas P) (hA : atlas.IsValid)

/-- The total quantity transition is the native coproduct comparison followed by its original type comparisons. -/
private theorem quantity_transition_hom {T T' : CoGrothendieck F} (f : T' ⟶ T)
    (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit) :
    (P.quantitySheaf valid atlas hA).transition f =
      inv (sigmaComparison (Scheme.Modules.pullback f.base)
        (fun j => originalQuantityTypeSheaf B (P.quantities.type j) T hD)) ≫
        Limits.Sigma.map (fun j => (B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1
          f hD hD' (P.quantities.type j)).hom) := rfl

/-- Restricting the original quantity family commutes with the actual quantity-sheaf and unit pullback transitions. -/
theorem quantityScalarMap_restrict {T T' : CoGrothendieck F} (f : T' ⟶ T)
    {hD : ∀ j, (B.setCarrier T j).IsLocallySplit}
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (P.quantitySheaf valid atlas hA).transition f ≫
        quantityScalarMap P valid atlas hA T' (restrictOriginalQuantities P valid f q) =
      (Scheme.Modules.pullback f.base).map (quantityScalarMap P valid atlas hA T q) ≫
        (RealizationFamilies.unitModulePullbackIso f.base).hom := by
  let hD' := fun j => carrier_locallySplit_along valid.1 f j (hD j)
  rewrite [quantity_transition_hom P valid atlas hA f hD hD']
  exact coproduct_scalar_restriction (Scheme.Modules.pullback f.base)
    (fun j => originalQuantityTypeSheaf B (P.quantities.type j) T hD)
    (fun j => originalQuantityTypeSheaf B (P.quantities.type j) T' hD')
    (fun j => B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1
      f hD hD' (P.quantities.type j))
    (RealizationFamilies.unitModulePullbackIso f.base).hom q

end SHIGURE.StackQuantities.ResidualScalarEvaluation
