import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityValues
import Formal.SHIGURE.Part2.StackQuantities.OriginalQuantityModels

/-! # Restriction of independent original quantity values

Restriction is constructed on the original input before taking a quotient.
It uses the primitive carrier comparison and coefficient pullback. The
cokernel projection comparison proves that the constructed quantity-module
restriction has exactly these original values, including on nonflat maps.
-/

noncomputable section

namespace SHIGURE.StackQuantities

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pseudofunctor Opposite SchemeDescent

universe u

variable {k : Type u} [CommRing k] {F : StackGeometry.SchemePF.{u}}
  {B : PrimitiveStructureOnStack F k} (P : StackQuantityProblem B) (valid : P.Valid)

/-- Restrict original relation-killing values using only their original
input linear extension, original carrier transitions, and coefficient pullback.
The quantity cokernel and its Hom equivalence do not enter this construction. -/
def restrictOriginalSheafQuantityValues {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (v : OriginalSheafQuantityValues T hD (unitModule T.base)
      (RealizationFamilies.unitModule_isQuasiCoherent T.base) p) :
    OriginalSheafQuantityValues T' hD' (unitModule T'.base)
      (RealizationFamilies.unitModule_isQuasiCoherent T'.base) p := by
  let e := sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T)
    (B.setCarrier T) hD (unitModule T.base)
    (RealizationFamilies.unitModule_isQuasiCoherent T.base) p.generators
  let e' := sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T')
    (B.setCarrier T') hD' (unitModule T'.base)
    (RealizationFamilies.unitModule_isQuasiCoherent T'.base) p.generators
  let G := Scheme.Modules.pullback f.base
  let τ₀ := B.typeTransition valid.1 f hD hD' p.generators
  let τ₁ := B.typeTransition valid.1 f hD hD' p.relations
  letI : IsIso τ₀ := B.typeTransition_isIso valid.1 f hD hD' p.generators
  letI : IsIso τ₁ := B.typeTransition_isIso valid.1 f hD hD' p.relations
  refine ⟨e' (inv τ₀ ≫ G.map (e.symm v.val) ≫
    (RealizationFamilies.unitModulePullbackIso f.base).hom), ?_⟩
  rw [Equiv.symm_apply_apply]
  apply (cancel_epi τ₁).mp
  rw [comp_zero]
  have nat := B.sheafLinearExpression_natural valid.1 valid.2.1
    valid.2.2.2.2.1 f hD hD' p.differential
  rw [← Category.assoc, ← nat, Category.assoc, IsIso.hom_inv_id_assoc,
    ← G.map_comp_assoc, v.property, G.map_zero, zero_comp]

/-- The direct original-value restriction has the expected generator formula:
compare the original input, then restrict coefficients and evaluate the old value. -/
theorem restrictOriginalSheafQuantityValues_generators {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (v : OriginalSheafQuantityValues T hD (unitModule T.base)
      (RealizationFamilies.unitModule_isQuasiCoherent T.base) p) :
    B.typeTransition valid.1 f hD hD' p.generators ≫
      (sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T')
        (B.setCarrier T') hD' (unitModule T'.base)
        (RealizationFamilies.unitModule_isQuasiCoherent T'.base) p.generators).symm
        (restrictOriginalSheafQuantityValues P valid f hD hD' p v).val =
      (Scheme.Modules.pullback f.base).map
        ((sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T)
          (B.setCarrier T) hD (unitModule T.base)
          (RealizationFamilies.unitModule_isQuasiCoherent T.base) p.generators).symm v.val) ≫
            (RealizationFamilies.unitModulePullbackIso f.base).hom := by
  haveI := B.typeTransition_isIso valid.1 f hD hD' p.generators
  simp only [restrictOriginalSheafQuantityValues, Equiv.symm_apply_apply,
    IsIso.hom_inv_id_assoc]

/-- The actual quantity-type restriction agrees with direct restriction of
original values. The proof uses the original generator projection formula,
rather than defining the original restriction by a quantity-Hom transport. -/
theorem originalSheafQuantityHomEquiv_restrict {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (hD' : ∀ j, (B.setCarrier T' j).IsLocallySplit)
    (p : QuantityType k B.ModuleSort B.SetSort B.linearSignature)
    (q : originalQuantityTypeSheaf B p T hD ⟶ unitModule T.base) :
    originalSheafQuantityHomEquiv T' hD' (unitModule T'.base)
        (RealizationFamilies.unitModule_isQuasiCoherent T'.base) p
        ((B.quantityTypePullbackIso valid.1 valid.2.1 valid.2.2.2.2.1 f hD hD' p).inv ≫
          (Scheme.Modules.pullback f.base).map q ≫
            (RealizationFamilies.unitModulePullbackIso f.base).hom) =
      restrictOriginalSheafQuantityValues P valid f hD hD' p
        (originalSheafQuantityHomEquiv T hD (unitModule T.base)
          (RealizationFamilies.unitModule_isQuasiCoherent T.base) p q) := by
  apply Subtype.ext
  apply (sheafInputHomEquiv (fun s => (B.moduleCarrier s).module T')
    (B.setCarrier T') hD' (unitModule T'.base)
    (RealizationFamilies.unitModule_isQuasiCoherent T'.base) p.generators).symm.injective
  rw [originalSheafQuantityHomEquiv_linearize]
  haveI := B.typeTransition_isIso valid.1 f hD hD' p.generators
  apply (cancel_epi (B.typeTransition valid.1 f hD hD' p.generators)).mp
  rw [restrictOriginalSheafQuantityValues_generators,
    originalSheafQuantityHomEquiv_linearize]
  rw [← Category.assoc,
    ← B.quantityTypePullbackIso_π valid.1 valid.2.1 valid.2.2.2.2.1 f hD hD' p]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]

/-- Restrict a whole family of independent original values componentwise
by the original carrier and coefficient-change construction. -/
def restrictOriginalSheafValues {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (v : OriginalSheafValues P T hD (unitModule T.base)
      (RealizationFamilies.unitModule_isQuasiCoherent T.base)) :
    OriginalSheafValues P T' (fun j => carrier_locallySplit_along valid.1 f j (hD j))
      (unitModule T'.base) (RealizationFamilies.unitModule_isQuasiCoherent T'.base) :=
  fun q => restrictOriginalSheafQuantityValues P valid f hD
    (fun j => carrier_locallySplit_along valid.1 f j (hD j)) (P.quantities.type q) (v q)

/-- Theorem 6.10: every original quantity component has the same restriction
as the actual constructed quantity maps, for every test-scheme morphism. -/
theorem restrictOriginalQuantities_values {T T' : CoGrothendieck F}
    (f : T' ⟶ T) (hD : ∀ j, (B.setCarrier T j).IsLocallySplit)
    (q : OriginalQuantitiesWithValues P T hD (unitModule T.base)) :
    (fun j => originalSheafQuantityHomEquiv T'
      (fun j => carrier_locallySplit_along valid.1 f j (hD j)) (unitModule T'.base)
      (RealizationFamilies.unitModule_isQuasiCoherent T'.base) (P.quantities.type j)
      (restrictOriginalQuantities P valid f q j)) =
    restrictOriginalSheafValues P valid f hD
      (fun j => originalSheafQuantityHomEquiv T hD (unitModule T.base)
        (RealizationFamilies.unitModule_isQuasiCoherent T.base) (P.quantities.type j) (q j)) := by
  funext j
  exact originalSheafQuantityHomEquiv_restrict P valid f hD _ (P.quantities.type j) (q j)

end SHIGURE.StackQuantities
