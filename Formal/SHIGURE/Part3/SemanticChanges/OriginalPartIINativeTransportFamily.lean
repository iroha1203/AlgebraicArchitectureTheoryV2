import Formal.SHIGURE.Part3.SemanticChanges.OriginalPartIINativeReferenceIso
import Formal.SHIGURE.Part3.SemanticChanges.CoefficientTheorySemantics

/-! Lift the scalar cells from the endpoint and common retained Law-model rows. -/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe bu bv iu iv cu cv

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalPartII

variable {B : Type bu} [Category.{bv} B] {I : Type iu} [Category.{iv} I]
variable (D : TheoryRows.{bu,bv,iu,iv,cu,cv} B I) {r : I}

/-- A coherent choice of common model along the coefficient or context base. -/
structure ReferenceSection where
  value (b : B) : (D.coeff r).obj (.mk b)
  image {b c : B} (f : b ⟶ c) : ((D.coeff r).map f.toLoc).toFunctor.obj (value b) ≅ value c
  unit (b : B) :
    (image (𝟙 b)).hom = ((D.coeff r).mapId (.mk b)).hom.toNatTrans.app (value b)
  comp {b c e : B} (f : b ⟶ c) (g : c ⟶ e) :
    (((D.coeff r).mapComp f.toLoc g.toLoc).hom.toNatTrans.app (value b)) ≫
      ((D.coeff r).map g.toLoc).toFunctor.map (image f).hom ≫ (image g).hom =
      (image (f ≫ g)).hom

namespace ReferenceSection

variable {D}
variable (M : ReferenceSection (r := r) D)

abbrev Model {b : B} {x : I} (i : x ⟶ r) :=
  ReferencedPrimitiveModel (D.pull b i).toFunctor (M.value b)

/-- Transport along the actual base map, with the whole-model reference. -/
def change {b c : B} {x : I} (i : x ⟶ r) (f : b ⟶ c) :
    M.Model (b := b) i ⥤ M.Model (b := c) i :=
  referenceMap ((D.coeff x).map f.toLoc).toFunctor ((D.coeff r).map f.toLoc).toFunctor
    (congrArg Cat.Hom.toFunctor (D.square f i).symm) (M.image f)

/-- Restrict along a theory arrow commuting with the inclusions. -/
def pull (b : B) {x y : I} {i : x ⟶ r} {j : y ⟶ r} (h : x ⟶ y) (e : h ≫ j = i) :
    M.Model (b := b) i ⥤ M.Model (b := b) j :=
  ReferencedPrimitiveModel.lift (D.pull b h).toFunctor
    (eqToIso (congrArg Cat.Hom.toFunctor ((D.pull_comp b h j).symm.trans
      (congrArg (D.pull b) e)))) (M.value b)

private theorem identity_reference (b : B) {x : I} (i : x ⟶ r) :
    referenceMap (𝟭 ((D.coeff x).obj (.mk b)))
      (𝟭 ((D.coeff r).obj (.mk b))) (rfl : _ ⋙ (D.pull b i).toFunctor = (D.pull b i).toFunctor ⋙ _)
      (Iso.refl (M.value b)) = 𝟭 (M.Model (b := b) i) := by
  rw [referenceMap_idReference]
  change ReferencedPrimitiveModel.lift (𝟭 _) (Iso.refl _) _ = _
  have obj (A : M.Model (b := b) i) :
      (ReferencedPrimitiveModel.lift (𝟭 _) (Iso.refl (D.pull b i).toFunctor) (M.value b)).obj A = A :=
    congrArg (fun ref => ReferencedPrimitiveModel.mk A.endpoint ref) (Iso.refl_trans A.reference)
  refine CategoryTheory.Functor.ext obj ?_
  intro A Z f
  apply Subtype.ext
  change f.val = (eqToHom (obj A)).val ≫ f.val ≫ (eqToHom (obj Z).symm).val
  simp only [reference_eqToHom_val, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The actual coefficient unit at a referenced model. -/
def unitIso (h : ∀ b, D.UnitNatural b) (b : B) {x : I} (i : x ⟶ r) :
    M.change i (𝟙 b) ≅ 𝟭 (M.Model (b := b) i) := by
  refine referenceMapIso (Cat.Hom.toNatIso ((D.coeff x).mapId (.mk b)))
    (Cat.Hom.toNatIso ((D.coeff r).mapId (.mk b))) ?_ ?_ ≪≫ eqToIso (M.identity_reference b i)
  · intro A
    have cell := congrArg (fun k => k.toNatTrans.app A) (h b i)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.eqToHom_app, eqToHom_refl, Category.comp_id] at cell
    have right := congrArg (fun k => eqToHom
      (congrArg (fun F => F.toFunctor.obj A) (D.square (𝟙 b) i).symm) ≫ k) cell
    simpa only [Cat.Hom.toNatIso, eqToHom_refl, eqToHom_trans_assoc, Category.id_comp,
      Category.comp_id, Category.assoc] using right.symm
  · change ((D.coeff r).mapId (.mk b)).hom.toNatTrans.app (M.value b) ≫
        𝟙 (M.value b) = (M.image (𝟙 b)).hom
    exact (Category.comp_id _).trans (M.unit b).symm

/-- The actual coefficient compositor uses both original cells, at the
endpoint and at the retained common model. -/
def compIso (h : ∀ {b c e : B} (f : b ⟶ c) (g : c ⟶ e), D.CompNatural f g)
    {b c e : B} (f : b ⟶ c) (g : c ⟶ e) {x : I} (i : x ⟶ r) :
    M.change i (f ≫ g) ≅ M.change i f ⋙ M.change i g := by
  let P := ((D.coeff x).map f.toLoc).toFunctor
  let Q := ((D.coeff x).map g.toLoc).toFunctor
  let C := ((D.coeff r).map f.toLoc).toFunctor
  let E := ((D.coeff r).map g.toLoc).toFunctor
  let k : (P ⋙ Q) ⋙ (D.pull e i).toFunctor = (D.pull b i).toFunctor ⋙ (C ⋙ E) :=
    congrArg Cat.Hom.toFunctor (D.comp_square f g i).symm
  let v := E.mapIso (M.image f) ≪≫ M.image g
  have composite : M.change i f ⋙ M.change i g = referenceMap (P ⋙ Q) (C ⋙ E) k v :=
    referenceMap_comp P Q C E _ _ k (M.image f) (M.image g)
  refine referenceMapIso (Cat.Hom.toNatIso ((D.coeff x).mapComp f.toLoc g.toLoc))
    (Cat.Hom.toNatIso ((D.coeff r).mapComp f.toLoc g.toLoc)) ?_ ?_ ≪≫ eqToIso composite.symm
  · intro A
    have cell := congrArg (fun k => k.toNatTrans.app A) (h f g i)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.eqToHom_app] at cell
    have rotated := congrArg (fun p => eqToHom
      (congrArg (fun F => F.toFunctor.obj A) (D.square (f ≫ g) i).symm) ≫ p ≫ eqToHom
      (congrArg (fun F => F.toFunctor.obj A) (D.comp_square f g i).symm)) cell
    simpa only [k, Cat.Hom.toNatIso, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.comp_id] using rotated.symm
  · simpa only [v, Iso.trans_hom, Category.assoc] using M.comp f g

private theorem reference_comp_val {X K : Type*} [Category* X] [Category* K]
    {red : X ⥤ K} {N : K} {A Z W : ReferencedPrimitiveModel red N}
    (f : A ⟶ Z) (g : Z ⟶ W) :
    (f ≫ g).val = f.val ≫ g.val := rfl

theorem unitIso_hom_val (h : ∀ b, D.UnitNatural b) (b : B) {x : I} (i : x ⟶ r)
    (A : M.Model (b := b) i) :
    (((M.unitIso h b i).hom.app A)).val =
      ((D.coeff x).mapId (.mk b)).hom.toNatTrans.app A.endpoint := by
  simp only [unitIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
    eqToHom_app, reference_comp_val, reference_eqToHom_val, eqToHom_refl,
    Category.comp_id, referenceMapIso_hom_val, Cat.Hom.toNatIso]

theorem compIso_hom_val
    (h : ∀ {b c e : B} (f : b ⟶ c) (g : c ⟶ e), D.CompNatural f g)
    {b c e : B} (f : b ⟶ c) (g : c ⟶ e) {x : I} (i : x ⟶ r)
    (A : M.Model (b := b) i) :
    (((M.compIso h f g i).hom.app A)).val =
      ((D.coeff x).mapComp f.toLoc g.toLoc).hom.toNatTrans.app A.endpoint := by
  simp only [compIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
    reference_comp_val, reference_eqToHom_val, referenceMapIso_hom_val, Cat.Hom.toNatIso,
    eqToHom_refl, Category.comp_id]

theorem compIso_inv_val
    (h : ∀ {b c e : B} (f : b ⟶ c) (g : c ⟶ e), D.CompNatural f g)
    {b c e : B} (f : b ⟶ c) (g : c ⟶ e) {x : I} (i : x ⟶ r)
    (A : M.Model (b := b) i) :
    (((M.compIso h f g i).inv.app A)).val =
      ((D.coeff x).mapComp f.toLoc g.toLoc).inv.toNatTrans.app A.endpoint := by
  simp only [compIso, Iso.trans_inv, NatTrans.comp_app, eqToIso.inv, eqToHom_app,
    reference_comp_val, reference_eqToHom_val, referenceMapIso_inv_val, Cat.Hom.toNatIso,
    eqToHom_refl, Category.id_comp]

private theorem change_endpoint {b c : B} {x : I} (i : x ⟶ r) (f : b ⟶ c)
    (A : M.Model (b := b) i) :
    ((M.change i f).obj A).endpoint =
      ((D.coeff x).map f.toLoc).toFunctor.obj A.endpoint := rfl

/-- At a fixed theory, lift the coefficient pseudofunctor by keeping the
actual coefficient cells on each law model, with its changed reference. -/
def coefficient (hu : ∀ b, D.UnitNatural b)
    (hc : ∀ {b c e : B} (f : b ⟶ c) (g : c ⟶ e), D.CompNatural f g)
    {x : I} (i : x ⟶ r) :
    Pseudofunctor (LocallyDiscrete B) Cat.{cv, max cu cv} := by
  refine LocallyDiscrete.mkPseudofunctor (fun b => Cat.of (M.Model (b := b) i))
    (fun f => (M.change i f).toCatHom)
    (fun b => Cat.Hom.isoMk (M.unitIso hu b i))
    (fun f g => Cat.Hom.isoMk (M.compIso hc f g i)) ?_ ?_ ?_
  · intro b c e t f g h
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_app, Cat.eqToHom_app]
    have transport : ((M.change i ((f ≫ g) ≫ h)).obj A) = ((M.change i (f ≫ (g ≫ h))).obj A) :=
      congrArg (fun k => (M.change i k).obj A) (Category.assoc f g h)
    change ((M.compIso hc (f ≫ g) h i).hom.app A).val ≫
      ((D.coeff x).map h.toLoc).toFunctor.map ((M.compIso hc f g i).hom.app A).val ≫
      𝟙 _ ≫ ((M.compIso hc g h i).inv.app ((M.change i f).obj A)).val ≫
      ((M.compIso hc f (g ≫ h) i).inv.app A).val = (eqToHom transport).val
    have underlying := congrArg (fun z => z.toNatTrans.app A.endpoint)
      (((D.coeff x).map₂_associator f.toLoc g.toLoc h.toLoc).symm)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Cat.associator_hom_toNatTrans, CategoryTheory.Functor.associator_hom_app] at underlying
    simp only [Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
      Cat.eqToHom_app] at underlying
    change
      ((D.coeff x).mapComp (f.toLoc ≫ g.toLoc) h.toLoc).hom.toNatTrans.app A.endpoint ≫
        ((D.coeff x).map h.toLoc).toFunctor.map
          (((D.coeff x).mapComp f.toLoc g.toLoc).hom.toNatTrans.app A.endpoint) ≫
        𝟙 _ ≫ ((D.coeff x).mapComp g.toLoc h.toLoc).inv.toNatTrans.app
          (((D.coeff x).map f.toLoc).toFunctor.obj A.endpoint) ≫
        ((D.coeff x).mapComp f.toLoc (g.toLoc ≫ h.toLoc)).inv.toNatTrans.app A.endpoint =
      _ at underlying
    simp only [Category.id_comp] at underlying
    simpa only [reference_eqToHom_val, change_endpoint, Quiver.Hom.comp_toLoc, Category.id_comp,
      compIso_hom_val, compIso_inv_val] using underlying
  · intro b c f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_app, Cat.eqToHom_app]
    have transport : ((M.change i (𝟙 b ≫ f)).obj A) = ((M.change i f).obj A) :=
      congrArg (fun k => (M.change i k).obj A) (Category.id_comp f)
    change ((M.compIso hc (𝟙 b) f i).hom.app A).val ≫
      ((D.coeff x).map f.toLoc).toFunctor.map ((M.unitIso hu b i).hom.app A).val ≫
      𝟙 _ = (eqToHom transport).val
    have underlying := congrArg (fun z => z.toNatTrans.app A.endpoint)
      (((D.coeff x).map₂_left_unitor f.toLoc).symm)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.leftUnitor_hom_toNatTrans, CategoryTheory.Functor.leftUnitor_hom_app] at underlying
    simp only [Strict.leftUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
      Cat.eqToHom_app] at underlying
    change
      ((D.coeff x).mapComp (𝟙 (.mk b)) f.toLoc).hom.toNatTrans.app A.endpoint ≫
        ((D.coeff x).map f.toLoc).toFunctor.map
          (((D.coeff x).mapId (.mk b)).hom.toNatTrans.app A.endpoint) ≫
        𝟙 _ = _ at underlying
    simp only [Category.comp_id] at underlying
    simpa only [reference_eqToHom_val, change_endpoint, Quiver.Hom.id_toLoc, Category.comp_id,
      unitIso_hom_val, compIso_hom_val] using underlying
  · intro b c f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    apply Subtype.ext
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_app, Cat.eqToHom_app]
    have transport : ((M.change i (f ≫ 𝟙 c)).obj A) = ((M.change i f).obj A) :=
      congrArg (fun k => (M.change i k).obj A) (Category.comp_id f)
    change ((M.compIso hc f (𝟙 c) i).hom.app A).val ≫
      ((M.unitIso hu c i).hom.app ((M.change i f).obj A)).val ≫
      𝟙 _ = (eqToHom transport).val
    have underlying := congrArg (fun z => z.toNatTrans.app A.endpoint)
      (((D.coeff x).map₂_right_unitor f.toLoc).symm)
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.rightUnitor_hom_toNatTrans, CategoryTheory.Functor.rightUnitor_hom_app] at underlying
    simp only [Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom,
      Cat.eqToHom_app] at underlying
    change
      ((D.coeff x).mapComp f.toLoc (𝟙 c).toLoc).hom.toNatTrans.app A.endpoint ≫
        ((D.coeff x).mapId (LocallyDiscrete.mk c)).hom.toNatTrans.app
          (((D.coeff x).map f.toLoc).toFunctor.obj A.endpoint) ≫
        𝟙 _ = _ at underlying
    simp only [Category.comp_id] at underlying
    simpa only [reference_eqToHom_val, change_endpoint, Quiver.Hom.id_toLoc, Category.comp_id,
      unitIso_hom_val, compIso_hom_val] using underlying

end ReferenceSection

end SHIGURE.SemanticChanges.OriginalPartII
