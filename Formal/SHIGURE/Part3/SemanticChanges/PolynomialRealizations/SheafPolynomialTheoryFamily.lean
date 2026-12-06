import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafInterpretationPullback
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialPseudofunctor
import Formal.SHIGURE.Part3.SemanticChanges.TheorySemanticsAssembly

/-! # Actual scheme coefficient rows for independent locally free polynomial models

Scheme pullback preserves the independent carriers, operations and original
Laws without choosing degree bounds. Its unit and composition cells retain
the native module-sheaf isomorphisms and their inverses. The whole theory
square and its native modifications assemble through the existing TheoryRows
API, with no equality-transport replacement for the scheme constraints.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels

open AlgebraicGeometry CategoryTheory SchemeDescent SemanticChanges Opposite

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]

/-- Arbitrary scheme pullback of the independent actual model, retaining its original rank labels. -/
def pullback (f : Y ⟶ X) (A : LocallyFreePolynomialModels X T) : LocallyFreePolynomialModels Y T :=
  ⟨A.1, A.str.pullback f, (fun s => (A.2.property.1 s).pullback),
    fun W q l => Structure.law_holds_of_iso (A.str.pullbackTestStructureIso f W q).symm
      (A.2.property.2 W (q ≫ f) l)⟩

/-- The underlying sheaf structure is literally the existing all-test pullback. -/
@[simp] theorem pullback_str (f : Y ⟶ X) (A : LocallyFreePolynomialModels X T) :
    (A.pullback f).str = A.str.pullback f := rfl

/-- Every pulled native model has its original composition comparison on the complete actual carriers. -/
def pullbackTestModelIso (f : Y ⟶ X) (A : LocallyFreePolynomialModels X T)
    (W : Scheme.{u}) (q : W ⟶ Y) :
    (A.pullback f).toModel W q ≅ A.toModel W (q ≫ f) :=
  ObjectProperty.isoMk _ (A.str.pullbackTestStructureIso f W q)

/-- Composition comparisons commute with every actual sheaf map, with no invertibility hypothesis. -/
private theorem pulledCarrierMap_test (f : Y ⟶ X) {E F : X.Modules} (a : E ⟶ F)
    {Z : Scheme.{u}} (g : Z ⟶ Y) (x : ModulePoint ((Scheme.Modules.pullback f).obj E) g) :
    (x ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map a)) ≫
        (Scheme.Modules.pullbackComp g f).hom.app F =
      (x ≫ (Scheme.Modules.pullbackComp g f).hom.app E) ≫
        (Scheme.Modules.pullback (g ≫ f)).map a := by
  simpa only [Category.assoc] using congrArg (fun k => x ≫ k)
    ((Scheme.Modules.pullbackComp g f).hom.naturality a)

/-- The same native map square commutes at each original typed input position. -/
private theorem pulledCarrierMap_assignment {S : Type u} (f : Y ⟶ X)
    {E F : S → X.Modules} (a : ∀ s, E s ⟶ F s) {Γ : List S}
    {Z : Scheme.{u}} (g : Z ⟶ Y)
    (xs : Assignment (fun s => ModulePoint ((Scheme.Modules.pullback f).obj (E s)) g) Γ) :
    (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (a s)))).map
        (fun s x => x ≫ (Scheme.Modules.pullbackComp g f).hom.app (F s)) =
      (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackComp g f).hom.app (E s))).map
        (fun s x => x ≫ (Scheme.Modules.pullback (g ≫ f)).map (a s)) := by
  apply Assignment.ext
  intro s v
  exact pulledCarrierMap_test f (a s) g (xs v)

namespace Hom

variable {A B : LocallyFreePolynomialModels X T}

/-- Pull back every linear model arrow, including rectangular and noninvertible state maps. -/
def pullback (f : Y ⟶ X) (H : Hom A B) :
    Hom (A.pullback f) (B.pullback f) where
  onSort s := (Scheme.Modules.pullback f).map (H.onSort s)
  total_comm Z g op xs := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _))).mp
    change (((A.str.pullback f).toStructure Z g).total op xs ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (H.onSort _))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _) =
      ((B.str.pullback f).toStructure Z g).total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback f).map (H.onSort s)))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _)
    rw [pulledCarrierMap_test, A.str.pullback_total, H.total_comm, B.str.pullback_total]
    exact congrArg ((B.str.toStructure Z (g ≫ f)).total op)
      (pulledCarrierMap_assignment f H.onSort g xs).symm
  quantity_comm Z g q xs := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _))).mp
    change (((A.str.pullback f).toStructure Z g).quantity q xs ≫
        (Scheme.Modules.pullback g).map ((Scheme.Modules.pullback f).map (H.onSort _))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _) =
      ((B.str.pullback f).toStructure Z g).quantity q
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback g).map
          ((Scheme.Modules.pullback f).map (H.onSort s)))) ≫
        (Scheme.Modules.pullbackComp g f).hom.app (B.str.carrier _)
    rw [pulledCarrierMap_test, A.str.pullback_quantity, H.quantity_comm, B.str.pullback_quantity]
    exact congrArg ((B.str.toStructure Z (g ≫ f)).quantity q)
      (pulledCarrierMap_assignment f H.onSort g xs).symm

/-- The pulled model arrow retains each original native module pullback map. -/
@[simp] theorem pullback_onSort (f : Y ⟶ X) (H : Hom A B) (s) :
    (H.pullback f).onSort s = (Scheme.Modules.pullback f).map (H.onSort s) := rfl

end Hom

/-- Scheme pullback acts on every independent model and every noninvertible linear arrow. -/
def pullbackFunctor (f : Y ⟶ X) : LocallyFreePolynomialModels X T ⥤ LocallyFreePolynomialModels Y T where
  obj A := A.pullback f
  map H := H.pullback f
  map_id A := by
    apply Hom.ext
    funext s
    exact (Scheme.Modules.pullback f).map_id (A.str.carrier s)
  map_comp H K := by
    apply Hom.ext
    funext s
    exact (Scheme.Modules.pullback f).map_comp (H.onSort s) (K.onSort s)

/-- Actual inverse module maps recover every original typed assignment. -/
private theorem inverseCarrierAssignment {S : Type u} {E F : S → X.Modules}
    (e : ∀ s, E s ≅ F s) {W : Scheme.{u}} (q : W ⟶ X) {Γ : List S}
    (xs : Assignment (fun s => ModulePoint (F s) q) Γ) :
    (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv)).map
      (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).hom) = xs := by
  apply Assignment.ext
  intro s v
  simp only [Assignment.map_apply, Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.inv_hom_id]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]

namespace Hom

/-- A primitive-preserving arrow with specified invertible carrier maps has the actual inverse arrow. -/
def isoOfCarrierIso {A B : LocallyFreePolynomialModels X T} (H : Hom A B)
    (e : ∀ s, A.str.carrier s ≅ B.str.carrier s)
    (same : ∀ s, H.onSort s = (e s).hom) : A ≅ B where
  hom := H
  inv := {
    onSort := fun s => (e s).inv
    total_comm := by
      intro W q op xs
      change (B.str.toStructure W q).total op xs ≫
          (Scheme.Modules.pullback q).map (e (T.signature.totalArity op).output).inv =
        (A.str.toStructure W q).total op
          (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv))
      apply (cancel_mono ((Scheme.Modules.pullback q).map
        (e (T.signature.totalArity op).output).hom)).mp
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
      have hh := H.total_comm W q op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv))
      change (A.str.toStructure W q).total op
          (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv)) ≫
          (Scheme.Modules.pullback q).map (H.onSort (T.signature.totalArity op).output) =
        (B.str.toStructure W q).total op
          ((xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv)).map
            (fun s x => x ≫ (Scheme.Modules.pullback q).map (H.onSort s))) at hh
      simp only [same] at hh
      rw [inverseCarrierAssignment e q xs] at hh
      exact hh.symm
    quantity_comm := by
      intro W q op xs
      change (B.str.toStructure W q).quantity op xs ≫
          (Scheme.Modules.pullback q).map (e (T.signature.quantityArity op).output).inv =
        (A.str.toStructure W q).quantity op
          (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv))
      apply (cancel_mono ((Scheme.Modules.pullback q).map
        (e (T.signature.quantityArity op).output).hom)).mp
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id]
      have hh := H.quantity_comm W q op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv))
      change (A.str.toStructure W q).quantity op
          (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv)) ≫
          (Scheme.Modules.pullback q).map (H.onSort (T.signature.quantityArity op).output) =
        (B.str.toStructure W q).quantity op
          ((xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map (e s).inv)).map
            (fun s x => x ≫ (Scheme.Modules.pullback q).map (H.onSort s))) at hh
      simp only [same] at hh
      rw [inverseCarrierAssignment e q xs] at hh
      exact hh.symm }
  hom_inv_id := by
    apply Hom.ext
    funext s
    change H.onSort s ≫ (e s).inv = 𝟙 _
    rw [same, Iso.hom_inv_id]
  inv_hom_id := by
    apply Hom.ext
    funext s
    change (e s).inv ≫ H.onSort s = 𝟙 _
    rw [same, Iso.inv_hom_id]

end Hom

/-- Equal test morphisms preserve the original total primitive with their actual equality comparison. -/
private theorem totalBaseCongr {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] (A : SheafPolynomialStructure X sig)
    {W : Scheme.{u}} {q q' : W ⟶ X} (w : q = q') (op : sig.Total)
    (xs : Assignment (A.toStructure W q).carrier (sig.totalArity op).inputs) :
    (A.toStructure W q).total op xs ≫ (Scheme.Modules.pullbackCongr w).hom.app (A.carrier _) =
      (A.toStructure W q').total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackCongr w).hom.app (A.carrier s))) := by
  subst q'
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl,
    NatTrans.id_app, CategoryTheory.Category.comp_id]
  exact congrArg ((A.toStructure W q).total op) (Assignment.map_id xs).symm

/-- Equal test morphisms retain the declared quantity and its original output sort. -/
private theorem quantityBaseCongr {sig : Signature.{u}}
    [IsEmpty sig.Rel] [IsEmpty sig.Partial] (A : SheafPolynomialStructure X sig)
    {W : Scheme.{u}} {q q' : W ⟶ X} (w : q = q') (op : sig.Quantity)
    (xs : Assignment (A.toStructure W q).carrier (sig.quantityArity op).inputs) :
    (A.toStructure W q).quantity op xs ≫ (Scheme.Modules.pullbackCongr w).hom.app (A.carrier _) =
      (A.toStructure W q').quantity op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackCongr w).hom.app (A.carrier s))) := by
  subst q'
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl,
    NatTrans.id_app, CategoryTheory.Category.comp_id]
  exact congrArg ((A.toStructure W q).quantity op) (Assignment.map_id xs).symm

/-- The actual module pullback identity preserves every independently supplied primitive. -/
def pullbackIdHom (A : LocallyFreePolynomialModels X T) : Hom (A.pullback (𝟙 X)) A where
  onSort s := (Scheme.Modules.pullbackId X).hom.app (A.str.carrier s)
  total_comm W q op xs := by
    change ((A.str.pullback (𝟙 X)).toStructure W q).total op xs ≫
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackId X).hom.app (A.str.carrier _)) =
      (A.str.toStructure W q).total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullbackId X).hom.app (A.str.carrier s))))
    rw [modulePullback_mapId_hom]
    simp only [← Category.assoc]
    rw [A.str.pullback_total, totalBaseCongr A.str]
    apply congrArg ((A.str.toStructure W q).total op)
    apply Assignment.ext
    intro s v
    simp only [Assignment.map_apply, Category.assoc, modulePullback_mapId_hom]
  quantity_comm W q op xs := by
    change ((A.str.pullback (𝟙 X)).toStructure W q).quantity op xs ≫
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackId X).hom.app (A.str.carrier _)) =
      (A.str.toStructure W q).quantity op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullbackId X).hom.app (A.str.carrier s))))
    rw [modulePullback_mapId_hom]
    simp only [← Category.assoc]
    rw [A.str.pullback_quantity, quantityBaseCongr A.str]
    apply congrArg ((A.str.toStructure W q).quantity op)
    apply Assignment.ext
    intro s v
    simp only [Assignment.map_apply, Category.assoc, modulePullback_mapId_hom]

/-- The actual identity module isomorphism gives the canonical identity model comparison. -/
def pullbackIdIso (A : LocallyFreePolynomialModels X T) : A.pullback (𝟙 X) ≅ A :=
  Hom.isoOfCarrierIso (pullbackIdHom A)
    (fun s => (Scheme.Modules.pullbackId X).app (A.str.carrier s)) (fun _ => rfl)

/-- The identity model comparison retains the complete native forward module map. -/
@[simp] theorem pullbackIdIso_hom_onSort (A : LocallyFreePolynomialModels X T) (s) :
    A.pullbackIdIso.hom.onSort s = (Scheme.Modules.pullbackId X).hom.app (A.str.carrier s) := rfl

/-- The identity model comparison retains the complete native inverse module map. -/
@[simp] theorem pullbackIdIso_inv_onSort (A : LocallyFreePolynomialModels X T) (s) :
    A.pullbackIdIso.inv.onSort s = (Scheme.Modules.pullbackId X).inv.app (A.str.carrier s) := rfl

/-- The native composition comparison preserves every total and quantity on every original test. -/
def pullbackCompHom (f : Y ⟶ X) (g : Z ⟶ Y) (A : LocallyFreePolynomialModels X T) :
    Hom ((A.pullback f).pullback g) (A.pullback (g ≫ f)) where
  onSort s := (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s)
  total_comm W h op xs := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp h (g ≫ f)).hom.app (A.str.carrier _))).mp
    change ((((A.str.pullback f).pullback g).toStructure W h).total op xs ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier _))) ≫
        (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app (A.str.carrier _) =
      ((A.str.pullback (g ≫ f)).toStructure W h).total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback h).map
          ((Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s)))) ≫
        (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app (A.str.carrier _)
    simp only [Category.assoc]
    rw [modulePullback_assoc_hom]
    simp only [← Category.assoc]
    have hfirst : (((A.str.pullback f).pullback g).toStructure W h).total op xs ≫
        (Scheme.Modules.pullbackComp h g).hom.app
          ((Scheme.Modules.pullback f).obj (A.str.carrier (T.signature.totalArity op).output)) =
      ((A.str.pullback f).toStructure W (h ≫ g)).total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackComp h g).hom.app
          ((Scheme.Modules.pullback f).obj (A.str.carrier s)))) :=
      SheafPolynomialStructure.pullback_total g (A.str.pullback f) W h op xs
    rw [hfirst, SheafPolynomialStructure.pullback_total f A.str W (h ≫ g) op,
      totalBaseCongr A.str (Category.assoc h g f) op,
      SheafPolynomialStructure.pullback_total (g ≫ f) A.str W h op]
    apply congrArg ((A.str.toStructure W (h ≫ (g ≫ f))).total op)
    apply Assignment.ext
    intro s v
    simpa only [Assignment.map_apply, Category.assoc] using congrArg
      (fun k => xs v ≫ k) (modulePullback_assoc_hom h g f (A.str.carrier s)).symm
  quantity_comm W h op xs := by
    apply (cancel_mono ((Scheme.Modules.pullbackComp h (g ≫ f)).hom.app (A.str.carrier _))).mp
    change ((((A.str.pullback f).pullback g).toStructure W h).quantity op xs ≫
        (Scheme.Modules.pullback h).map ((Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier _))) ≫
        (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app (A.str.carrier _) =
      ((A.str.pullback (g ≫ f)).toStructure W h).quantity op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback h).map
          ((Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s)))) ≫
        (Scheme.Modules.pullbackComp h (g ≫ f)).hom.app (A.str.carrier _)
    simp only [Category.assoc]
    rw [modulePullback_assoc_hom]
    simp only [← Category.assoc]
    have hfirst : (((A.str.pullback f).pullback g).toStructure W h).quantity op xs ≫
        (Scheme.Modules.pullbackComp h g).hom.app
          ((Scheme.Modules.pullback f).obj (A.str.carrier (T.signature.quantityArity op).output)) =
      ((A.str.pullback f).toStructure W (h ≫ g)).quantity op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullbackComp h g).hom.app
          ((Scheme.Modules.pullback f).obj (A.str.carrier s)))) :=
      SheafPolynomialStructure.pullback_quantity g (A.str.pullback f) W h op xs
    rw [hfirst, SheafPolynomialStructure.pullback_quantity f A.str W (h ≫ g) op,
      quantityBaseCongr A.str (Category.assoc h g f) op,
      SheafPolynomialStructure.pullback_quantity (g ≫ f) A.str W h op]
    apply congrArg ((A.str.toStructure W (h ≫ (g ≫ f))).quantity op)
    apply Assignment.ext
    intro s v
    simpa only [Assignment.map_apply, Category.assoc] using congrArg
      (fun k => xs v ≫ k) (modulePullback_assoc_hom h g f (A.str.carrier s)).symm

/-- The actual composition module isomorphism gives the canonical two-stage model comparison. -/
def pullbackCompIso (f : Y ⟶ X) (g : Z ⟶ Y) (A : LocallyFreePolynomialModels X T) :
    (A.pullback f).pullback g ≅ A.pullback (g ≫ f) :=
  Hom.isoOfCarrierIso (pullbackCompHom f g A)
    (fun s => (Scheme.Modules.pullbackComp g f).app (A.str.carrier s)) (fun _ => rfl)

/-- The composition model comparison retains the original forward module comparison. -/
@[simp] theorem pullbackCompIso_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : LocallyFreePolynomialModels X T) (s) :
    (A.pullbackCompIso f g).hom.onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) := rfl

/-- The composition model comparison retains the original inverse module comparison. -/
@[simp] theorem pullbackCompIso_inv_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : LocallyFreePolynomialModels X T) (s) :
    (A.pullbackCompIso f g).inv.onSort s =
      (Scheme.Modules.pullbackComp g f).inv.app (A.str.carrier s) := rfl

/-- The scheme identity comparison is natural in every independent sheaf arrow. -/
def pullbackId (X : Scheme.{u}) : pullbackFunctor (T := T) (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => A.pullbackIdIso) (by
    intro A B H
    apply Hom.ext
    funext s
    exact (Scheme.Modules.pullbackId X).hom.naturality (H.onSort s))

/-- The native scheme composition comparison is natural in every rectangular sheaf arrow. -/
def pullbackComp (f : Y ⟶ X) (g : Z ⟶ Y) :
    pullbackFunctor (T := T) f ⋙ pullbackFunctor g ≅ pullbackFunctor (g ≫ f) :=
  NatIso.ofComponents (fun A => A.pullbackCompIso f g) (by
    intro A B H
    apply Hom.ext
    funext s
    exact (Scheme.Modules.pullbackComp g f).hom.naturality (H.onSort s))

/-- Native identity comparison readout, retaining the whole actual forward map. -/
@[simp] theorem pullbackId_hom_onSort (A : LocallyFreePolynomialModels X T) (s) :
    ((pullbackId X).hom.app A).onSort s = (Scheme.Modules.pullbackId X).hom.app (A.str.carrier s) := rfl

/-- Native identity comparison readout, retaining the whole actual inverse map. -/
@[simp] theorem pullbackId_inv_onSort (A : LocallyFreePolynomialModels X T) (s) :
    ((pullbackId X).inv.app A).onSort s = (Scheme.Modules.pullbackId X).inv.app (A.str.carrier s) := rfl

/-- Native composition comparison readout, retaining the whole actual forward map. -/
@[simp] theorem pullbackComp_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : LocallyFreePolynomialModels X T) (s) :
    ((pullbackComp f g).hom.app A).onSort s = (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) := rfl

/-- Native composition comparison readout, retaining the whole actual inverse map. -/
@[simp] theorem pullbackComp_inv_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : LocallyFreePolynomialModels X T) (s) :
    ((pullbackComp f g).inv.app A).onSort s = (Scheme.Modules.pullbackComp g f).inv.app (A.str.carrier s) := rfl

/-- Original polynomial models and all primitive-preserving linear arrows form a scheme pseudofunctor. -/
def coefficientPseudofunctor (T : Theory.{u})
    [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial] :
    Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u,u+1} := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun X => Cat.of (LocallyFreePolynomialModels X.unop T))
    (fun f => (pullbackFunctor (T := T) f.unop).toCatHom)
    (fun X => Cat.Hom.isoMk (pullbackId (T := T) X.unop))
    (fun f g => Cat.Hom.isoMk (pullbackComp (T := T)
      f.unop g.unop).symm)
    ?_ ?_ ?_
  · intro W X Y Z f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
      Cat.associator_hom_app, Cat.eqToHom_app]
    apply Hom.ext
    funext s
    have coherence := congrArg (fun η => η.app (A.str.carrier s))
      (Scheme.Modules.pseudofunctor_associativity h.unop g.unop f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, eqToHom_app, comp_onSort,
      Hom.pullback_onSort, pullbackComp_hom_onSort,
      pullbackComp_inv_onSort, id_onSort,
      eqToHom_onSort] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.eqToHom_app]
    apply Hom.ext
    funext s
    have coherence := congrArg (fun η => η.app (A.str.carrier s))
      (Scheme.Modules.pseudofunctor_left_unitality f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
      eqToHom_app, comp_onSort, Hom.pullback_onSort,
      pullbackComp_inv_onSort, pullbackId_hom_onSort,
      id_onSort, eqToHom_onSort] using coherence
  · intro X Y f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, Cat.eqToHom_app]
    apply Hom.ext
    funext s
    have coherence := congrArg (fun η => η.app (A.str.carrier s))
      (Scheme.Modules.pseudofunctor_right_unitality f.unop)
    simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
      eqToHom_app, comp_onSort, Hom.pullback_onSort,
      pullbackComp_inv_onSort, pullbackId_hom_onSort,
      id_onSort, eqToHom_onSort] using coherence

section TheorySquare

variable {S : Theory.{u}} [IsEmpty S.signature.Rel] [IsEmpty S.signature.Partial]

/-- The actual composition comparison evaluates by its whole original module map. -/
@[simp] theorem pullbackTestModelIso_hom_apply (f : Y ⟶ X) (A : LocallyFreePolynomialModels X T)
    (W : Scheme.{u}) (q : W ⟶ Y) (s) (x) :
    (A.pullbackTestModelIso f W q).hom.hom.onSort s x =
      x ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.str.carrier s) := rfl

/-- Native interpretation and scheme pullback have the same total primitive on the actual common carriers. -/
private theorem pullback_interpretation_total (f : Y ⟶ X) (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (W : Scheme.{u}) (q : W ⟶ Y) (op : S.signature.Total)
    (xs : Assignment
      (fun s => ModulePoint ((Scheme.Modules.pullback f).obj (A.str.carrier (i.onSort s))) q)
      (S.signature.totalArity op).inputs) :
    (((A.interpretationPullback i).pullback f).str.toStructure W q).total op xs =
      (i.pullback.obj ((A.pullback f).toModel W q)).obj.total op xs := by
  apply (cancel_mono ((Scheme.Modules.pullbackComp q f).hom.app
    (A.str.carrier (i.onSort (S.signature.totalArity op).output)))).mp
  have left := SheafPolynomialStructure.pullback_total f (A.interpretationStructure i) W q op xs
  rw [interpretationStructure_total] at left
  have right := (i.pullback.map (A.pullbackTestModelIso f W q).hom).hom.total_comm op xs
  have maps : (i.pullback.map (A.pullbackTestModelIso f W q).hom).hom.onSort =
      fun s x => x ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.str.carrier (i.onSort s)) := by
    funext s x
    simp only [Interpretation.pullback_map_apply, pullbackTestModelIso_hom_apply]
  rw [maps] at right
  exact left.trans right.symm

/-- The same actual square retains every marked quantity and its declared output sort. -/
private theorem pullback_interpretation_quantity (f : Y ⟶ X) (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (W : Scheme.{u}) (q : W ⟶ Y) (op : S.signature.Quantity)
    (xs : Assignment
      (fun s => ModulePoint ((Scheme.Modules.pullback f).obj (A.str.carrier (i.onSort s))) q)
      (S.signature.quantityArity op).inputs) :
    (((A.interpretationPullback i).pullback f).str.toStructure W q).quantity op xs =
      (i.pullback.obj ((A.pullback f).toModel W q)).obj.quantity op xs := by
  apply (cancel_mono ((Scheme.Modules.pullbackComp q f).hom.app
    (A.str.carrier (i.onSort (S.signature.quantityArity op).output)))).mp
  have left := SheafPolynomialStructure.pullback_quantity f (A.interpretationStructure i) W q op xs
  rw [interpretationStructure_quantity] at left
  have right := (i.pullback.map (A.pullbackTestModelIso f W q).hom).hom.quantity_comm op xs
  have maps : (i.pullback.map (A.pullbackTestModelIso f W q).hom).hom.onSort =
      fun s x => x ≫ (Scheme.Modules.pullbackComp q f).hom.app (A.str.carrier (i.onSort s)) := by
    funext s x
    simp only [Interpretation.pullback_map_apply, pullbackTestModelIso_hom_apply]
  rw [maps] at right
  exact left.trans right.symm

/-- The complete Law-carrying native model agrees after arbitrary scheme pullback and interpretation. -/
theorem pullback_interpretation_native (f : Y ⟶ X) (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) (W : Scheme.{u}) (q : W ⟶ Y) :
    ((A.interpretationPullback i).pullback f).toModel W q =
      i.pullback.obj ((A.pullback f).toModel W q) := by
  apply ObjectProperty.FullSubcategory.ext
  refine Structure.ext rfl (heq_of_eq ?_) (heq_of_eq ?_) (heq_of_eq ?_) ?_ (heq_of_eq ?_)
  · funext op xs
    exact pullback_interpretation_total f i A W q op xs
  · funext r
    exact isEmptyElim r
  · funext p
    exact isEmptyElim p
  · exact Function.hfunext (by rfl) (fun p _ _ => isEmptyElim p)
  · funext op xs
    exact pullback_interpretation_quantity f i A W q op xs

/-- Whole independent objects, including their original rank labels, agree around the actual square. -/
theorem pullback_interpretation (f : Y ⟶ X) (i : Interpretation S T)
    (A : LocallyFreePolynomialModels X T) :
    (A.interpretationPullback i).pullback f = (A.pullback f).interpretationPullback i := by
  apply object_ext (A := (A.interpretationPullback i).pullback f)
    (B := (A.pullback f).interpretationPullback i) rfl
  apply str_eq_of_toModel_eq (A := (A.interpretationPullback i).pullback f)
    (B := (A.pullback f).interpretationPullback i) rfl
  intro W q
  exact (pullback_interpretation_native f i A W q).trans
    ((A.pullback f).interpretationPullback_toModel i W q).symm

/-- The actual square is an equality of the whole functors on all models and all sheaf maps. -/
theorem interpretation_coefficient_square (f : Y ⟶ X) (i : Interpretation S T) :
    interpretationPullbackFunctor (X := X) i ⋙ pullbackFunctor f =
      pullbackFunctor f ⋙ interpretationPullbackFunctor i := by
  refine CategoryTheory.Functor.ext (pullback_interpretation f i) ?_
  intro A B H
  apply Hom.ext
  funext s
  simp only [Functor.comp_map, comp_onSort, eqToHom_onSort,
    interpretationPullbackFunctor_map_onSort, eqToHom_refl, Category.comp_id, Category.id_comp]
  change (Scheme.Modules.pullback f).map (H.onSort (i.onSort s)) =
    (Scheme.Modules.pullback f).map (H.onSort (i.onSort s))
  rfl

end TheorySquare

/-- The actual scheme and theory rows, retaining native coefficient unit and composition isomorphisms. -/
def schemeRows : TheoryRows Scheme.{u}ᵒᵖ PolynomialRealizations.PolynomialTheory.{u}ᵒᵖ where
  coeff T := coefficientPseudofunctor T.unop.obj
  pull X {T S} i :=
    (PolynomialTheory.modelPullback (X := X.unop) (P := S.unop) (Q := T.unop) i.unop).toCatHom
  pull_id X T := by
    apply Cat.ext
    change PolynomialTheory.modelPullback (X := X.unop) (𝟙 T.unop) =
      𝟭 (LocallyFreePolynomialModels X.unop T.unop.obj)
    exact PolynomialTheory.modelPullback_id (X := X.unop) T.unop
  pull_comp X {T S V} i j := by
    apply Cat.ext
    change PolynomialTheory.modelPullback (X := X.unop) (j.unop ≫ i.unop) =
      PolynomialTheory.modelPullback (X := X.unop) i.unop ⋙
        PolynomialTheory.modelPullback (X := X.unop) j.unop
    exact PolynomialTheory.modelPullback_comp (X := X.unop) j.unop i.unop
  square {X Y} f {T S} i := by
    apply Cat.ext
    change PolynomialTheory.modelPullback (X := X.unop) i.unop ⋙ pullbackFunctor f.unop =
      pullbackFunctor f.unop ⋙ PolynomialTheory.modelPullback i.unop
    exact Quotient.inductionOn
      (motive := fun (a : S.unop.obj ⟶ T.unop.obj) =>
        PolynomialTheory.modelPullback (X := X.unop)
            (ObjectProperty.homMk a : S.unop ⟶ T.unop) ⋙ pullbackFunctor f.unop =
          pullbackFunctor f.unop ⋙ PolynomialTheory.modelPullback
            (ObjectProperty.homMk a : S.unop ⟶ T.unop))
      i.unop.hom (fun representative => interpretation_coefficient_square f.unop representative)

/-- Native coefficient identity is natural across the whole actual theory action. -/
theorem scheme_unit_natural (X : Scheme.{u}ᵒᵖ) : schemeRows.UnitNatural X := by
  intro T S i
  apply TheoryRows.rectangle_by_tests
    (test := fun s : S.unop.obj.signature.SortType => carrier (X := X.unop) (T := S.unop.obj) s)
    (separate := fun {A B : LocallyFreePolynomialModels X.unop S.unop.obj} {H K : A ⟶ B} same =>
      carrier_jointly_faithful (X := X.unop) (T := S.unop.obj) (A := A) (B := B) (H := H) (K := K) same)
  intro A s
  change HEq
    (((pullbackId X.unop).hom.app ((PolynomialTheory.modelPullback i.unop).obj A)).onSort s)
    (((PolynomialTheory.modelPullback i.unop).map ((pullbackId X.unop).hom.app A)).onSort s)
  exact Quotient.inductionOn
    (motive := fun (a : S.unop.obj ⟶ T.unop.obj) => HEq
      (((pullbackId X.unop).hom.app
        ((PolynomialTheory.modelPullback (ObjectProperty.homMk a : S.unop ⟶ T.unop)).obj A)).onSort s)
      (((PolynomialTheory.modelPullback (ObjectProperty.homMk a : S.unop ⟶ T.unop)).map
        ((pullbackId X.unop).hom.app A)).onSort s))
    i.unop.hom (fun representative => by
      change HEq ((Scheme.Modules.pullbackId X.unop).hom.app (A.str.carrier (representative.onSort s)))
        ((Scheme.Modules.pullbackId X.unop).hom.app (A.str.carrier (representative.onSort s)))
      rfl)

/-- Native coefficient composition is natural across every interpreted object and arbitrary rectangular arrow. -/
theorem scheme_comp_natural {X Y Z : Scheme.{u}ᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    schemeRows.CompNatural f g := by
  intro T S i
  apply TheoryRows.rectangle_by_tests
    (test := fun s : S.unop.obj.signature.SortType => carrier (X := Z.unop) (T := S.unop.obj) s)
    (separate := fun {A B : LocallyFreePolynomialModels Z.unop S.unop.obj} {H K : A ⟶ B} same =>
      carrier_jointly_faithful (X := Z.unop) (T := S.unop.obj) (A := A) (B := B) (H := H) (K := K) same)
  intro A s
  change HEq
    (((pullbackComp f.unop g.unop).inv.app ((PolynomialTheory.modelPullback i.unop).obj A)).onSort s)
    (((PolynomialTheory.modelPullback i.unop).map ((pullbackComp f.unop g.unop).inv.app A)).onSort s)
  exact Quotient.inductionOn
    (motive := fun (a : S.unop.obj ⟶ T.unop.obj) => HEq
      (((pullbackComp f.unop g.unop).inv.app
        ((PolynomialTheory.modelPullback (ObjectProperty.homMk a : S.unop ⟶ T.unop)).obj A)).onSort s)
      (((PolynomialTheory.modelPullback (ObjectProperty.homMk a : S.unop ⟶ T.unop)).map
        ((pullbackComp f.unop g.unop).inv.app A)).onSort s))
    i.unop.hom (fun representative => by
      change HEq
        ((Scheme.Modules.pullbackComp g.unop f.unop).inv.app (A.str.carrier (representative.onSort s)))
        ((Scheme.Modules.pullbackComp g.unop f.unop).inv.app (A.str.carrier (representative.onSort s)))
      rfl)

/-- Setting 7.1's actual scheme-valued polynomial family, built from the original model and module data. -/
def schemeCoefficientFamily : CoefficientTheoryFamily Scheme.{u}ᵒᵖ PolynomialRealizations.PolynomialTheory.{u} :=
  schemeRows.assemble scheme_unit_natural scheme_comp_natural

/-- Every fiber retains all independent actual structures and their original rank labels. -/
@[simp] theorem schemeCoefficientFamily_fiber (X : Scheme.{u}ᵒᵖ) (T : PolynomialRealizations.PolynomialTheory.{u}) :
    schemeCoefficientFamily.fiber X T = Cat.of (LocallyFreePolynomialModels X.unop T.obj) := rfl

/-- Theory action is the original quotient of the whole unrestricted native pullback. -/
@[simp] theorem schemeCoefficientFamily_theoryPullback (X : Scheme.{u}ᵒᵖ)
    {S T : PolynomialRealizations.PolynomialTheory.{u}} (i : S ⟶ T) :
    schemeCoefficientFamily.theoryPullback X i = PolynomialTheory.modelPullback (X := X.unop) i := rfl

/-- Coefficient action is the original scheme pullback on every independent object and every arrow. -/
@[simp] theorem schemeCoefficientFamily_coefficientChange {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    (T : PolynomialRealizations.PolynomialTheory.{u}) :
    schemeCoefficientFamily.coefficientChange f T = pullbackFunctor (T := T.obj) f.unop := rfl

/-- Interchange is the actual whole-functor equality of scheme and theory pullback. -/
theorem schemeCoefficientFamily_interchange {X Y : Scheme.{u}ᵒᵖ} (f : X ⟶ Y)
    {S T : PolynomialRealizations.PolynomialTheory.{u}} (i : S ⟶ T) :
    schemeCoefficientFamily.interchange f i =
      eqToIso (congrArg Cat.Hom.toFunctor (schemeRows.square f i.op)) :=
  schemeRows.readInterchange scheme_unit_natural scheme_comp_natural f i

/-- The assembled coefficient unit retains the entire actual native module identity comparison. -/
theorem schemeCoefficientFamily_coefficientUnit (X : Scheme.{u}ᵒᵖ)
    (T : PolynomialRealizations.PolynomialTheory.{u}) :
    schemeCoefficientFamily.coefficientUnit X T = pullbackId (T := T.obj) X.unop :=
  schemeRows.readCoeffUnit scheme_unit_natural scheme_comp_natural X T

/-- The assembled coefficient compositor retains the whole forward native module composition comparison. -/
theorem schemeCoefficientFamily_coefficientComposition {X Y Z : Scheme.{u}ᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (T : PolynomialRealizations.PolynomialTheory.{u}) :
    schemeCoefficientFamily.coefficientComposition f g T = pullbackComp (T := T.obj) f.unop g.unop :=
  schemeRows.readCoeffComp scheme_unit_natural scheme_comp_natural f g T

/-- The theory unit is exactly the existing native whole-functor identity comparison. -/
theorem schemeCoefficientFamily_theoryUnit (X : Scheme.{u}ᵒᵖ)
    (T : PolynomialRealizations.PolynomialTheory.{u}) :
    schemeCoefficientFamily.theoryUnit X T =
      eqToIso (congrArg Cat.Hom.toFunctor (schemeRows.pull_id X (op T))).symm :=
  schemeRows.readUnit scheme_unit_natural scheme_comp_natural X T

/-- The theory compositor is exactly the existing native whole-functor composition comparison. -/
theorem schemeCoefficientFamily_theoryComposition (X : Scheme.{u}ᵒᵖ)
    {S T V : PolynomialRealizations.PolynomialTheory.{u}} (i : S ⟶ T) (j : T ⟶ V) :
    schemeCoefficientFamily.theoryComposition X i j =
      eqToIso (congrArg Cat.Hom.toFunctor (schemeRows.pull_comp X j.op i.op)).symm :=
  schemeRows.readComp scheme_unit_natural scheme_comp_natural X i j

/-- Forgetting the separate bound commutes with the original bounded model's actual scheme pullback. -/
theorem pullback_ofBounded {rank : T.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds T.signature} (f : Y ⟶ X)
    (A : SheafPolynomialModel X T rank d) :
    (ofBounded A).pullback f = ofBounded (SheafPolynomialModel.pullback f A) := by
  apply object_ext (A := (ofBounded A).pullback f)
    (B := ofBounded (SheafPolynomialModel.pullback f A)) rfl
  rfl

/-- Every heterogeneous bounded sheaf map keeps the same full pulled raw component. -/
@[simp] theorem pullback_boundedHom_onSort {m n : T.signature.SortType → ℕ}
    {d e : SheafPolynomialDegreeBounds T.signature} (f : Y ⟶ X)
    (A : SheafPolynomialModel X T m d) (B : SheafPolynomialModel X T n e)
    (H : SheafPolynomialHom A B) (s) :
    ((boundedHomEquiv A B H).pullback f).onSort s = (SheafPolynomialHom.pullback f H).onSort s := rfl

/-- Whole native evaluation retains the arbitrary original pulled module-sheaf map on every further test. -/
@[simp] theorem Hom.pullback_native_apply (f : Y ⟶ X) {A B : LocallyFreePolynomialModels X T}
    (H : A ⟶ B) (W : Scheme.{u}) (q : W ⟶ Y) (s) (x) :
    ((H.pullback f).toNativeModelHom W q).hom.onSort s x =
      x ≫ (Scheme.Modules.pullback q).map ((Scheme.Modules.pullback f).map (H.onSort s)) := rfl

end SHIGURE.PolynomialRealizations.LocallyFreePolynomialModels
