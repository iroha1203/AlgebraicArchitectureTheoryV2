import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialBoundedPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPullbackCoherence

/-! # Transport to arbitrary actual carrier sheaves

The target carrier family may differ from the source family. Native
structure isomorphisms generate all original Laws, and actual linear
transport retains the given degree and rank proofs.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent
variable {X : Scheme.{u}}

/-- Encoding retains the whole assignment under a map between different carrier families. -/
private theorem transport_input_map {S : Type u} (E F : S → X.Modules)
    (h : ∀ s, E s ⟶ F s) (Γ : List S) {Y : Scheme.{u}} (g : Y ⟶ X)
    (xs : Assignment (fun s => ModulePoint (E s) g) Γ) :
    (polynomialInputPointEquiv E Γ g).symm xs ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap h Γ) =
      (polynomialInputPointEquiv F Γ g).symm
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (h s))) := by
  apply (polynomialInputPointEquiv F Γ g).injective
  rw [polynomialInputPointEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

namespace SheafPolynomialStructure
variable {sig : Signature.{u}} (A : SheafPolynomialStructure X sig)
  (F : sig.SortType → X.Modules) (e : ∀ s, A.carrier s ≅ F s)

/-- Inverse input and forward output carrier isomorphisms transport the independent primitives. -/
def transport : SheafPolynomialStructure X sig where
  carrier := F
  total f := ((SheafNaturalMap.ofModuleHom
    (polynomialInputModuleMap (fun s => (e s).inv) (sig.totalArity f).inputs)).comp
      (A.total f)).comp (SheafNaturalMap.ofModuleHom (e (sig.totalArity f).output).hom)
  quantity q := ((SheafNaturalMap.ofModuleHom
    (polynomialInputModuleMap (fun s => (e s).inv) (sig.quantityArity q).inputs)).comp
      (A.quantity q)).comp (SheafNaturalMap.ofModuleHom (e (sig.quantityArity q).output).hom)

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]
/-- Each transported total primitive reads the original assignment through the actual inverse carrier maps. -/
theorem transport_total (Y : Scheme.{u}) (g : Y ⟶ X) (f : sig.Total)
    (xs : Assignment (fun s => ModulePoint (F s) g) (sig.totalArity f).inputs) :
    ((A.transport F e).toStructure Y g).total f xs =
      (A.toStructure Y g).total f
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv)) ≫
          (Scheme.Modules.pullback g).map (e (sig.totalArity f).output).hom := by
  change (A.total f).app Y g
      (((polynomialInputPointEquiv F _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap (fun s => (e s).inv) _)) ≫ _ = _
  rw [transport_input_map]
  rfl

/-- Every transported quantity has the same whole input and output carrier readout. -/
theorem transport_quantity (Y : Scheme.{u}) (g : Y ⟶ X) (q : sig.Quantity)
    (xs : Assignment (fun s => ModulePoint (F s) g) (sig.quantityArity q).inputs) :
    ((A.transport F e).toStructure Y g).quantity q xs =
      (A.toStructure Y g).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv)) ≫
          (Scheme.Modules.pullback g).map (e (sig.quantityArity q).output).hom := by
  change (A.quantity q).app Y g
      (((polynomialInputPointEquiv F _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap (fun s => (e s).inv) _)) ≫ _ = _
  rw [transport_input_map]
  rfl

/-- Actual forward and inverse carrier maps cancel on every original typed position. -/
private theorem transport_assignment_cancel (Y : Scheme.{u}) (g : Y ⟶ X)
    (Γ : List sig.SortType) (xs : Assignment (A.toStructure Y g).carrier Γ) :
    (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).hom)).map
        (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv) = xs := by
  apply Assignment.ext
  intro s v
  change (xs.get v ≫ (Scheme.Modules.pullback g).map (e s).hom) ≫
      (Scheme.Modules.pullback g).map (e s).inv = xs.get v
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Forward maps are genuine native maps between the old and transported test structures. -/
def transportTestStructureMap (Y : Scheme.{u}) (g : Y ⟶ X) :
    StructureMap (A.toStructure Y g) ((A.transport F e).toStructure Y g) where
  onSort s x := x ≫ (Scheme.Modules.pullback g).map (e s).hom
  total_comm f xs := by
    rw [transport_total]
    have h := A.transport_assignment_cancel F e Y g (sig.totalArity f).inputs xs
    exact congrArg (fun a : Assignment (A.toStructure Y g).carrier (sig.totalArity f).inputs =>
      (A.toStructure Y g).total f a ≫
        (Scheme.Modules.pullback g).map (e (sig.totalArity f).output).hom) h.symm
  quantity_comm q xs := by
    rw [transport_quantity]
    have h := A.transport_assignment_cancel F e Y g (sig.quantityArity q).inputs xs
    exact congrArg (fun a : Assignment (A.toStructure Y g).carrier (sig.quantityArity q).inputs =>
      (A.toStructure Y g).quantity q a ≫
        (Scheme.Modules.pullback g).map (e (sig.quantityArity q).output).hom) h.symm
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- Every actual carrier isomorphism induces a bijection of module-valued points. -/
private theorem transport_point_bijective (Y : Scheme.{u}) (g : Y ⟶ X) (s) :
    Function.Bijective (fun x : ModulePoint (A.carrier s) g =>
      x ≫ (Scheme.Modules.pullback g).map (e s).hom) := by
  constructor
  · intro x y h
    have hh := congrArg (fun z => z ≫ (Scheme.Modules.pullback g).map (e s).inv) h
    simpa only [Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id] using hh
  · intro y
    refine ⟨y ≫ (Scheme.Modules.pullback g).map (e s).inv, ?_⟩
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Native test isomorphisms compare the original and arbitrary transported carrier families. -/
def transportTestStructureIso (Y : Scheme.{u}) (g : Y ⟶ X) :
    A.toStructure Y g ≅ (A.transport F e).toStructure Y g :=
  (A.transportTestStructureMap F e Y g).iso_of_bijective_reflects
    (fun s => A.transport_point_bijective F e Y g s)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- Arbitrary actual linear carrier transport preserves each original independent degree bound. -/
theorem HasDegreeBounds.transport (hE : ∀ s, IsFiniteLocallyFreeModule (A.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F s))
    (d : SheafPolynomialDegreeBounds sig) (hA : A.HasDegreeBounds d) :
    (A.transport F e).HasDegreeBounds d := by
  constructor
  · intro f
    exact HasSheafDegreeLE.linearTransport
      (polynomialInputModuleMap (fun s => (e s).inv) (sig.totalArity f).inputs)
      (e (sig.totalArity f).output).hom
      (polynomialInputModule_finiteLocallyFree A.carrier (sig.totalArity f).inputs hE)
      (polynomialInputModule_finiteLocallyFree F (sig.totalArity f).inputs hF)
      (hE _) (hF _) (d.total f) (hA.1 f)
  · intro q
    exact HasSheafDegreeLE.linearTransport
      (polynomialInputModuleMap (fun s => (e s).inv) (sig.quantityArity q).inputs)
      (e (sig.quantityArity q).output).hom
      (polynomialInputModule_finiteLocallyFree A.carrier (sig.quantityArity q).inputs hE)
      (polynomialInputModule_finiteLocallyFree F (sig.quantityArity q).inputs hF)
      (hE _) (hF _) (d.quantity q) (hA.2 q)
end SheafPolynomialStructure

namespace SheafPolynomialModel
variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
  (A : SheafPolynomialModel X T n d)
  (F : T.signature.SortType → X.Modules) (e : ∀ s, A.str.carrier s ≅ F s)

/-- Transport to arbitrary actual carriers, deriving their rank and all original Laws from native isomorphisms. -/
def transport : SheafPolynomialModel X T n d where
  str := A.str.transport F e
  carrierRank s := (A.carrierRank s).ofIso (e s)
  bounded := SheafPolynomialStructure.HasDegreeBounds.transport A.str F e
    (fun s => (A.carrierRank s).1) (fun s => ((A.carrierRank s).ofIso (e s)).1) d A.bounded
  holds Y g l := Structure.law_holds_of_iso
    (A.str.transportTestStructureIso F e Y g) (A.holds Y g l)

/-- Every original sort has exactly the supplied target sheaf, retaining the numerical rank label independently. -/
@[simp] theorem transport_carrier (s : T.signature.SortType) :
    (A.transport F e).str.carrier s = F s := rfl

/-- The actual forward carrier isomorphisms preserve every original model primitive. -/
def transportHom : SheafPolynomialHom A (A.transport F e) where
  onSort s := (e s).hom
  total_comm Y g := (A.str.transportTestStructureMap F e Y g).total_comm
  quantity_comm Y g := (A.str.transportTestStructureMap F e Y g).quantity_comm

/-- The forward whole primitive equations generate the actual inverse and the native model isomorphism. -/
def transportIso : A ≅ A.transport F e :=
  SheafPolynomialHom.isoOfCarrierIso (A.transportHom F e) e (fun _ => rfl)

/-- Reading the actual transport isomorphism recovers each original forward carrier map. -/
@[simp] theorem transportIso_hom_onSort (s : T.signature.SortType) :
    (A.transportIso F e).hom.onSort s = (e s).hom := rfl

/-- Reading its genuine inverse recovers the corresponding original inverse carrier map. -/
@[simp] theorem transportIso_inv_onSort (s : T.signature.SortType) :
    (A.transportIso F e).inv.onSort s = (e s).inv := rfl

end SheafPolynomialModel
end SHIGURE.PolynomialRealizations
