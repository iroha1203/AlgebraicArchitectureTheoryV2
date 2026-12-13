import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelPullback

/-! # Changing carrier frames of polynomial sheaf structures and models -/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SchemeDescent Opposite

variable {X : Scheme.{u}}

/-- Encoding the original typed assignment commutes with the actual finite carrier map. -/
private theorem frame_input_symm_map {S : Type u} (E : S → X.Modules)
    (h : ∀ s, E s ⟶ E s) (Γ : List S) {Y : Scheme.{u}} (g : Y ⟶ X)
    (xs : Assignment (fun s => ModulePoint (E s) g) Γ) :
    (polynomialInputPointEquiv E Γ g).symm xs ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap h Γ) =
      (polynomialInputPointEquiv E Γ g).symm
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (h s))) := by
  apply (polynomialInputPointEquiv E Γ g).injective
  rw [polynomialInputPointEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rfl

namespace SheafPolynomialStructure

variable {sig : Signature.{u}} (A : SheafPolynomialStructure X sig)
    (e : ∀ s, A.carrier s ≅ A.carrier s)

/-- Change actual carrier frames, using inverse input frames and forward output frames.
Implementation notes: carriers remain the same module sheaves, while the independently
specified operations are conjugated as whole natural maps on every test scheme. -/
def reframe : SheafPolynomialStructure X sig where
  carrier := A.carrier
  total f := ((SheafNaturalMap.ofModuleHom
    (polynomialInputModuleMap (fun s => (e s).inv) (sig.totalArity f).inputs)).comp
      (A.total f)).comp (SheafNaturalMap.ofModuleHom (e (sig.totalArity f).output).hom)
  quantity q := ((SheafNaturalMap.ofModuleHom
    (polynomialInputModuleMap (fun s => (e s).inv) (sig.quantityArity q).inputs)).comp
      (A.quantity q)).comp (SheafNaturalMap.ofModuleHom (e (sig.quantityArity q).output).hom)

variable [IsEmpty sig.Rel] [IsEmpty sig.Partial]

/-- The reframed total primitive retains every original typed argument and its actual output frame. -/
theorem reframe_total (Y : Scheme.{u}) (g : Y ⟶ X) (f : sig.Total)
    (xs : Assignment (A.toStructure Y g).carrier (sig.totalArity f).inputs) :
    ((A.reframe e).toStructure Y g).total f xs =
      (A.toStructure Y g).total f
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv)) ≫
          (Scheme.Modules.pullback g).map (e (sig.totalArity f).output).hom := by
  change (A.total f).app Y g
      (((polynomialInputPointEquiv A.carrier _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap (fun s => (e s).inv) _)) ≫ _ = _
  rw [frame_input_symm_map]
  rfl

/-- The reframed quantity uses its original declared output sort and the same native frame formula. -/
theorem reframe_quantity (Y : Scheme.{u}) (g : Y ⟶ X) (q : sig.Quantity)
    (xs : Assignment (A.toStructure Y g).carrier (sig.quantityArity q).inputs) :
    ((A.reframe e).toStructure Y g).quantity q xs =
      (A.toStructure Y g).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv)) ≫
          (Scheme.Modules.pullback g).map (e (sig.quantityArity q).output).hom := by
  change (A.quantity q).app Y g
      (((polynomialInputPointEquiv A.carrier _ g).symm xs) ≫
        (Scheme.Modules.pullback g).map (polynomialInputModuleMap (fun s => (e s).inv) _)) ≫ _ = _
  rw [frame_input_symm_map]
  rfl

/-- Forward then inverse frame maps cancel at each original typed position. -/
private theorem frame_assignment_cancel (Y : Scheme.{u}) (g : Y ⟶ X)
    (Γ : List sig.SortType) (xs : Assignment (A.toStructure Y g).carrier Γ) :
    (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).hom)).map
        (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv) = xs := by
  apply Assignment.ext
  intro s v
  change (xs.get v ≫ (Scheme.Modules.pullback g).map (e s).hom) ≫
      (Scheme.Modules.pullback g).map (e s).inv = xs.get v
  simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- The forward carrier frames give an actual native structure map on each test scheme. -/
def reframeTestStructureMap (Y : Scheme.{u}) (g : Y ⟶ X) :
    StructureMap (A.toStructure Y g) ((A.reframe e).toStructure Y g) where
  onSort s x := x ≫ (Scheme.Modules.pullback g).map (e s).hom
  total_comm f xs := by
    rw [reframe_total]
    have h := A.frame_assignment_cancel e Y g (sig.totalArity f).inputs xs
    exact congrArg (fun a : Assignment (A.toStructure Y g).carrier (sig.totalArity f).inputs =>
      (A.toStructure Y g).total f a ≫
        (Scheme.Modules.pullback g).map (e (sig.totalArity f).output).hom) h.symm
  quantity_comm q xs := by
    rw [reframe_quantity]
    have h := A.frame_assignment_cancel e Y g (sig.quantityArity q).inputs xs
    exact congrArg (fun a : Assignment (A.toStructure Y g).carrier (sig.quantityArity q).inputs =>
      (A.toStructure Y g).quantity q a ≫
        (Scheme.Modules.pullback g).map (e (sig.quantityArity q).output).hom) h.symm
  relation_mem r := isEmptyElim r
  partial_mem p := isEmptyElim p
  partial_comm p := isEmptyElim p

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- A pulled-back actual carrier isomorphism acts bijectively on original module-valued points. -/
private theorem frame_point_bijective (Y : Scheme.{u}) (g : Y ⟶ X) (s) :
    Function.Bijective (fun x : ModulePoint (A.carrier s) g =>
      x ≫ (Scheme.Modules.pullback g).map (e s).hom) := by
  constructor
  · intro x y h
    have hh := congrArg (fun z => z ≫ (Scheme.Modules.pullback g).map (e s).inv) h
    simpa only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id] using hh
  · intro y
    refine ⟨y ≫ (Scheme.Modules.pullback g).map (e s).inv, ?_⟩
    simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- Every test structure is natively isomorphic to its changed actual carrier frame. -/
def reframeTestStructureIso (Y : Scheme.{u}) (g : Y ⟶ X) :
    A.toStructure Y g ≅ (A.reframe e).toStructure Y g :=
  (A.reframeTestStructureMap e Y g).iso_of_bijective_reflects
    (fun s => A.frame_point_bijective e Y g s)
    (fun r => isEmptyElim r) (fun p => isEmptyElim p)

omit [IsEmpty sig.Rel] [IsEmpty sig.Partial] in
/-- Every primitive keeps the original independent degree bound under actual carrier frames. -/
theorem HasDegreeBounds.reframe (hE : ∀ s, IsFiniteLocallyFreeModule (A.carrier s))
    (d : SheafPolynomialDegreeBounds sig) (hA : A.HasDegreeBounds d) :
    (A.reframe e).HasDegreeBounds d := by
  constructor
  · intro f
    let hI := polynomialInputModule_finiteLocallyFree A.carrier (sig.totalArity f).inputs hE
    exact (hA.1 f).linearTransport _ _ hI hI (hE _) (hE _) (d.total f)
  · intro q
    let hI := polynomialInputModule_finiteLocallyFree A.carrier (sig.quantityArity q).inputs hE
    exact (hA.2 q).linearTransport _ _ hI hI (hE _) (hE _) (d.quantity q)

end SheafPolynomialStructure

namespace SheafPolynomialModel

variable {T : Theory.{u}} [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}
  (A : SheafPolynomialModel X T n d) (e : ∀ s, A.str.carrier s ≅ A.str.carrier s)

/-- Actual frame transport retains all ranks, degree bounds and original Laws.
The Law witness is generated by the native all-test structure isomorphism. -/
def reframe : SheafPolynomialModel X T n d where
  str := A.str.reframe e
  carrierRank s := (A.carrierRank s).ofIso (e s)
  bounded := SheafPolynomialStructure.HasDegreeBounds.reframe A.str e (fun s => (A.carrierRank s).1) d A.bounded
  holds Y g l := Structure.law_holds_of_iso (A.str.reframeTestStructureIso e Y g) (A.holds Y g l)

/-- Forward frames are actual linear model arrows with all original primitive equations. -/
def reframeHom : SheafPolynomialHom A (A.reframe e) where
  onSort s := (e s).hom
  total_comm Y g := (A.str.reframeTestStructureMap e Y g).total_comm
  quantity_comm Y g := (A.str.reframeTestStructureMap e Y g).quantity_comm

/-- Inverse frames preserve every original primitive of the reframed model. -/
def reframeInvHom : SheafPolynomialHom (A.reframe e) A where
  onSort s := (e s).inv
  total_comm Y g f xs := by
    change ((A.str.reframe e).toStructure Y g).total f xs ≫
        (Scheme.Modules.pullback g).map (e (T.signature.totalArity f).output).inv =
      (A.str.toStructure Y g).total f
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv))
    rw [A.str.reframe_total e Y g f xs]
    change ((A.str.toStructure Y g).total f _ ≫
        (Scheme.Modules.pullback g).map (e _).hom) ≫
        (Scheme.Modules.pullback g).map (e _).inv = _
    simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
  quantity_comm Y g q xs := by
    change ((A.str.reframe e).toStructure Y g).quantity q xs ≫
        (Scheme.Modules.pullback g).map (e (T.signature.quantityArity q).output).inv =
      (A.str.toStructure Y g).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map (e s).inv))
    rw [A.str.reframe_quantity e Y g q xs]
    change ((A.str.toStructure Y g).quantity q _ ≫
        (Scheme.Modules.pullback g).map (e _).hom) ≫
        (Scheme.Modules.pullback g).map (e _).inv = _
    simp only [CategoryTheory.Category.assoc, ← CategoryTheory.Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

/-- Actual forward/inverse frames form a whole isomorphism in the polynomial model category. -/
def reframeIso : A ≅ A.reframe e where
  hom := A.reframeHom e
  inv := A.reframeInvHom e
  hom_inv_id := by
    apply SheafPolynomialHom.ext
    funext s
    exact (e s).hom_inv_id
  inv_hom_id := by
    apply SheafPolynomialHom.ext
    funext s
    exact (e s).inv_hom_id

/-- The actual forward model isomorphism retains the given forward sheaf frame at every sort. -/
@[simp] theorem reframeIso_hom_onSort (s : T.signature.SortType) :
    (A.reframeIso e).hom.onSort s = (e s).hom := rfl

/-- The actual inverse model isomorphism retains the given inverse sheaf frame at every sort. -/
@[simp] theorem reframeIso_inv_onSort (s : T.signature.SortType) :
    (A.reframeIso e).inv.onSort s = (e s).inv := rfl

end SheafPolynomialModel

namespace SheafPolynomialTwoThreeDescentExamples

/-- Minus the actual identity is an involutive carrier isomorphism in the module-sheaf category. -/
def negativeIdentityIso {Y : Scheme} (E : Y.Modules) : E ≅ E where
  hom := -𝟙 E
  inv := -𝟙 E
  hom_inv_id := by simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    CategoryTheory.Category.id_comp]
  inv_hom_id := by simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
    CategoryTheory.Category.id_comp]

end SheafPolynomialTwoThreeDescentExamples

end SHIGURE.PolynomialRealizations
