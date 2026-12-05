import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.SheafPolynomialModelPullback

/-! # Canonical polynomial model pullback comparisons

The native module identity and composition isomorphisms preserve the actual
polynomial primitives on every test. Their inverses preserve primitives by
the original forward square and the two inverse equations. All naturality
statements retain arbitrary rectangular module maps between the models.
-/

universe u
noncomputable section
namespace SHIGURE.PolynomialRealizations

open AlgebraicGeometry CategoryTheory SchemeDescent

variable {X Y Z : Scheme.{u}} {T : Theory.{u}}
  [IsEmpty T.signature.Rel] [IsEmpty T.signature.Partial]
  {n : T.signature.SortType → ℕ} {d : SheafPolynomialDegreeBounds T.signature}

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

namespace SheafPolynomialHom

/-- A primitive-preserving arrow with specified invertible carrier maps has the actual inverse arrow. -/
def isoOfCarrierIso {A B : SheafPolynomialModel X T n d} (H : SheafPolynomialHom A B)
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
    apply SheafPolynomialHom.ext
    funext s
    change H.onSort s ≫ (e s).inv = 𝟙 _
    rw [same, Iso.hom_inv_id]
  inv_hom_id := by
    apply SheafPolynomialHom.ext
    funext s
    change (e s).inv ≫ H.onSort s = 𝟙 _
    rw [same, Iso.inv_hom_id]

end SheafPolynomialHom

namespace SheafPolynomialStructure

/-- Equal test morphisms preserve the original total primitive with their actual equality comparison. -/
private theorem total_base_congr {sig : Signature.{u}}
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
private theorem quantity_base_congr {sig : Signature.{u}}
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

end SheafPolynomialStructure

namespace SheafPolynomialModel

/-- The actual module pullback identity preserves every independently supplied primitive. -/
def pullbackIdHom (A : SheafPolynomialModel X T n d) : SheafPolynomialHom (A.pullback (𝟙 X)) A where
  onSort s := (Scheme.Modules.pullbackId X).hom.app (A.str.carrier s)
  total_comm W q op xs := by
    change ((A.str.pullback (𝟙 X)).toStructure W q).total op xs ≫
        (Scheme.Modules.pullback q).map ((Scheme.Modules.pullbackId X).hom.app (A.str.carrier _)) =
      (A.str.toStructure W q).total op
        (xs.map (fun s x => x ≫ (Scheme.Modules.pullback q).map
          ((Scheme.Modules.pullbackId X).hom.app (A.str.carrier s))))
    rw [modulePullback_mapId_hom]
    simp only [← Category.assoc]
    rw [A.str.pullback_total, A.str.total_base_congr]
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
    rw [A.str.pullback_quantity, A.str.quantity_base_congr]
    apply congrArg ((A.str.toStructure W q).quantity op)
    apply Assignment.ext
    intro s v
    simp only [Assignment.map_apply, Category.assoc, modulePullback_mapId_hom]

/-- The actual identity module isomorphism gives the canonical identity model comparison. -/
def pullbackIdIso (A : SheafPolynomialModel X T n d) : A.pullback (𝟙 X) ≅ A :=
  SheafPolynomialHom.isoOfCarrierIso (pullbackIdHom A)
    (fun s => (Scheme.Modules.pullbackId X).app (A.str.carrier s)) (fun _ => rfl)

/-- The identity model comparison retains the complete native forward module map. -/
@[simp] theorem pullbackIdIso_hom_onSort (A : SheafPolynomialModel X T n d) (s) :
    A.pullbackIdIso.hom.onSort s = (Scheme.Modules.pullbackId X).hom.app (A.str.carrier s) := rfl

/-- The identity model comparison retains the complete native inverse module map. -/
@[simp] theorem pullbackIdIso_inv_onSort (A : SheafPolynomialModel X T n d) (s) :
    A.pullbackIdIso.inv.onSort s = (Scheme.Modules.pullbackId X).inv.app (A.str.carrier s) := rfl

/-- The native composition comparison preserves every total and quantity on every original test. -/
def pullbackCompHom (f : Y ⟶ X) (g : Z ⟶ Y) (A : SheafPolynomialModel X T n d) :
    SheafPolynomialHom ((A.pullback f).pullback g) (A.pullback (g ≫ f)) where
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
      A.str.total_base_congr (Category.assoc h g f) op,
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
      A.str.quantity_base_congr (Category.assoc h g f) op,
      SheafPolynomialStructure.pullback_quantity (g ≫ f) A.str W h op]
    apply congrArg ((A.str.toStructure W (h ≫ (g ≫ f))).quantity op)
    apply Assignment.ext
    intro s v
    simpa only [Assignment.map_apply, Category.assoc] using congrArg
      (fun k => xs v ≫ k) (modulePullback_assoc_hom h g f (A.str.carrier s)).symm

/-- The actual composition module isomorphism gives the canonical two-stage model comparison. -/
def pullbackCompIso (f : Y ⟶ X) (g : Z ⟶ Y) (A : SheafPolynomialModel X T n d) :
    (A.pullback f).pullback g ≅ A.pullback (g ≫ f) :=
  SheafPolynomialHom.isoOfCarrierIso (pullbackCompHom f g A)
    (fun s => (Scheme.Modules.pullbackComp g f).app (A.str.carrier s)) (fun _ => rfl)

/-- The composition model comparison retains the original forward module comparison. -/
@[simp] theorem pullbackCompIso_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : SheafPolynomialModel X T n d) (s) :
    (A.pullbackCompIso f g).hom.onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) := rfl

/-- The composition model comparison retains the original inverse module comparison. -/
@[simp] theorem pullbackCompIso_inv_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : SheafPolynomialModel X T n d) (s) :
    (A.pullbackCompIso f g).inv.onSort s =
      (Scheme.Modules.pullbackComp g f).inv.app (A.str.carrier s) := rfl

end SheafPolynomialModel

namespace SheafPolynomialHom

variable {aRank bRank : T.signature.SortType → ℕ}
  {aBounds bBounds : SheafPolynomialDegreeBounds T.signature}
  {A : SheafPolynomialModel X T aRank aBounds} {B : SheafPolynomialModel X T bRank bBounds}

/-- The identity comparison is natural in every heterogeneous linear model arrow. -/
theorem pullbackId_naturality (H : SheafPolynomialHom A B) :
    (H.pullback (𝟙 X)).comp B.pullbackIdIso.hom = A.pullbackIdIso.hom.comp H := by
  apply SheafPolynomialHom.ext
  funext s
  exact (Scheme.Modules.pullbackId X).hom.naturality (H.onSort s)

/-- The composition comparison is natural in every rectangular and noninvertible model arrow. -/
theorem pullbackComp_naturality (f : Y ⟶ X) (g : Z ⟶ Y) (H : SheafPolynomialHom A B) :
    ((H.pullback f).pullback g).comp (B.pullbackCompIso f g).hom =
      (A.pullbackCompIso f g).hom.comp (H.pullback (g ≫ f)) := by
  apply SheafPolynomialHom.ext
  funext s
  exact (Scheme.Modules.pullbackComp g f).hom.naturality (H.onSort s)

end SheafPolynomialHom

/-- Actual identity pullback is naturally isomorphic to the identity model functor. -/
def sheafPolynomialModelPullbackId (X : Scheme.{u}) :
    sheafPolynomialModelPullback (T := T) (n := n) (d := d) (𝟙 X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun A => A.pullbackIdIso) (by
    intro A B H
    exact H.pullbackId_naturality)

/-- Two actual pullback functors are naturally isomorphic to the composite-base pullback. -/
def sheafPolynomialModelPullbackComp (f : Y ⟶ X) (g : Z ⟶ Y) :
    sheafPolynomialModelPullback (T := T) (n := n) (d := d) f ⋙
        sheafPolynomialModelPullback g ≅ sheafPolynomialModelPullback (g ≫ f) :=
  NatIso.ofComponents (fun A => A.pullbackCompIso f g) (by
    intro A B H
    exact H.pullbackComp_naturality f g)

/-- The identity natural isomorphism reads the actual module identity constraint. -/
@[simp] theorem sheafPolynomialModelPullbackId_hom_onSort (A : SheafPolynomialModel X T n d) (s) :
    ((sheafPolynomialModelPullbackId X).hom.app A).onSort s =
      (Scheme.Modules.pullbackId X).hom.app (A.str.carrier s) := rfl

/-- Its inverse natural isomorphism reads the actual inverse module identity constraint. -/
@[simp] theorem sheafPolynomialModelPullbackId_inv_onSort (A : SheafPolynomialModel X T n d) (s) :
    ((sheafPolynomialModelPullbackId X).inv.app A).onSort s =
      (Scheme.Modules.pullbackId X).inv.app (A.str.carrier s) := rfl

/-- The composition natural isomorphism reads the original forward module constraint. -/
@[simp] theorem sheafPolynomialModelPullbackComp_hom_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : SheafPolynomialModel X T n d) (s) :
    ((sheafPolynomialModelPullbackComp f g).hom.app A).onSort s =
      (Scheme.Modules.pullbackComp g f).hom.app (A.str.carrier s) := rfl

/-- Its inverse natural isomorphism reads the original inverse module composition constraint. -/
@[simp] theorem sheafPolynomialModelPullbackComp_inv_onSort (f : Y ⟶ X) (g : Z ⟶ Y)
    (A : SheafPolynomialModel X T n d) (s) :
    ((sheafPolynomialModelPullbackComp f g).inv.app A).onSort s =
      (Scheme.Modules.pullbackComp g f).inv.app (A.str.carrier s) := rfl

/-- Transport of equal models reads the corresponding equality of actual carrier sheaves. -/
@[simp] theorem sheafPolynomial_eqToHom_onSort {A B : SheafPolynomialModel X T n d}
    (h : A = B) (s) : (eqToHom h).onSort s =
      eqToHom (congrArg (fun M : SheafPolynomialModel X T n d => M.str.carrier s) h) := by
  subst B
  rfl

end SHIGURE.PolynomialRealizations
