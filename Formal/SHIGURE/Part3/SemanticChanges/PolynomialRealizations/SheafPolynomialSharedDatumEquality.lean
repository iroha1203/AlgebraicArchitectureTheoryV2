import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialSharedReduct

/-! # Equality of the whole original shared datum from a carrier identity -/

universe u

noncomputable section

namespace SHIGURE.PolynomialRealizations.FixedShared

open AlgebraicGeometry CategoryTheory LocallyFreePolynomialModels

variable {X : Scheme.{u}}

section NativeStructure

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- An original map given by the carrier equality transports fixes all actual primitive operations. -/
private theorem structure_eq_of_carrierCast {A B : LocallyFreePolynomialModels X T}
    (same : A.str.carrier = B.str.carrier) (H : A ⟶ B)
    (maps : ∀ s, H.onSort s = eqToHom (congrFun same s)) : A.str = B.str := by
  rcases A with ⟨rankA, ⟨⟨E, totalA, quantityA⟩, localA, lawsA⟩⟩
  rcases B with ⟨rankB, ⟨⟨F, totalB, quantityB⟩, localB, lawsB⟩⟩
  change E = F at same
  cases same
  have identity (s : T.signature.SortType) : H.onSort s = 𝟙 (E s) :=
    (maps s).trans (eqToHom_refl _ _)
  have identityOnTest (Y : Scheme.{u}) (g : Y ⟶ X) :
      H.onSort.eval Y g = fun _ => _root_.id := by
    funext s x
    change x ≫ (Scheme.Modules.pullback g).map (H.onSort s) = x
    rw [identity s, CategoryTheory.Functor.map_id, Category.comp_id]
  apply SheafPolynomialStructure.ext
    (A := ⟨E, totalA, quantityA⟩) (B := ⟨E, totalB, quantityB⟩) rfl
  · apply heq_of_eq
    funext f
    apply SheafNaturalMap.ext
    intro Y g x
    have preserved := H.total_comm Y g f (polynomialInputPointEquiv E (T.signature.totalArity f).inputs g x)
    rw [identity, CategoryTheory.Functor.map_id, Category.comp_id, identityOnTest, Assignment.map_id] at preserved
    change (totalA f).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) =
      (totalB f).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) at preserved
    simpa only [Equiv.symm_apply_apply] using preserved
  · apply heq_of_eq
    funext q
    apply SheafNaturalMap.ext
    intro Y g x
    have preserved := H.quantity_comm Y g q (polynomialInputPointEquiv E (T.signature.quantityArity q).inputs g x)
    rw [identity, CategoryTheory.Functor.map_id, Category.comp_id, identityOnTest, Assignment.map_id] at preserved
    change (quantityA q).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) =
      (quantityB q).app Y g ((polynomialInputPointEquiv E _ g).symm
        (polynomialInputPointEquiv E _ g x)) at preserved
    simpa only [Equiv.symm_apply_apply] using preserved

end NativeStructure

variable {K : Signature.{u}} [IsEmpty K.Rel] [IsEmpty K.Partial]

/-- The shared theory has no relation data to recover from a carrier transport when identifying the
fixed datum in Construction 7.5. -/
local instance datumEmptyRelation : IsEmpty K.emptyTheory.signature.Rel :=
  show IsEmpty K.Rel from inferInstance

/-- In Construction 7.5, once the carriers are identified and the map acts by that transport,
only total operations and quantities remain to compare since relations and partial maps are absent. -/
local instance datumEmptyPartial : IsEmpty K.emptyTheory.signature.Partial :=
  show IsEmpty K.Partial from inferInstance

/-- Read the actual sheaf carrier, preserving all identity and composition maps. -/
def SharedModels.carrierAt (s : K.SortType) : SharedModels X K ⥤ X.Modules where
  obj A := A.str.carrier s
  map H := H.hom.onSort s
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A shared map with equality transports as its carrier components determines the
equality of the original whole datum, and is exactly the resulting equality map. -/
theorem SharedModels.hom_eq_carrierCast {A B : SharedModels X K}
    (same : A.str.carrier = B.str.carrier) (H : A ⟶ B)
    (maps : ∀ s, H.hom.onSort s = eqToHom (congrFun same s)) :
    ∃ h : A = B, H = eqToHom h := by
  have eq : A = B := SharedModels.ext (structure_eq_of_carrierCast (T := K.emptyTheory) same H.hom maps)
  refine ⟨eq, SharedModels.hom_ext (fun s => ?_)⟩
  exact (maps s).trans (SharedModels.eqToHom_onSort eq s).symm

end SHIGURE.PolynomialRealizations.FixedShared
