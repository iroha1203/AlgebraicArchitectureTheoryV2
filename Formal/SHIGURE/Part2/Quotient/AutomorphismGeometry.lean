import Formal.SHIGURE.Part2.Quotient.RealizationIsoScheme
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_

/-!
# Automorphism schemes of actual realizations

Section 6.4's automorphism group represents actual structure-preserving
isomorphisms on every test scheme. Its group laws are transported through
mathlib's representation of group-valued presheaves.

## Implementation notes

The underlying affine scheme is the actual isomorphism equation scheme.
Representing its group-valued test functor avoids expanding sheaf-pullback
coherence into the group-object associativity proof.
-/

namespace SHIGURE.RealizationFamilies.Quotient

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open SHIGURE.SchemeDescent SHIGURE.MinimalScheme
open scoped CategoryTheory.MonObj

noncomputable section

universe u

/-- An abstract representation transports the group-valued Yoneda isomorphism to a multiplicative point equivalence. -/
private def groupRepresentationPoints {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X : C) (F : Cᵒᵖ ⥤ GrpCat) (r : (F ⋙ forget _).RepresentableBy X) (A : C) :
    letI := GrpObj.ofRepresentableBy X F r
    (A ⟶ X) ≃* F.obj (op A) := by
  letI := GrpObj.ofRepresentableBy X F r
  let e := yonedaGrpObjIsoOfRepresentableBy X F r
  exact { toEquiv := r.homEquiv
          map_mul' := fun a c => (e.hom.app (op A)).hom.map_mul a c }

/-- A representable group functor supplies an actual group object through mathlib's Yoneda construction. -/
private def groupOfRepresentation {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X : C) (F : Cᵒᵖ ⥤ GrpCat) (r : (F ⋙ forget _).RepresentableBy X) : Grp C := by
  letI := GrpObj.ofRepresentableBy X F r
  exact ⟨X⟩

/-- A natural homomorphism of represented group functors induces the actual morphism of group objects. -/
@[irreducible] private def groupMapOfRepresentations {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X Y : C) (F H : Cᵒᵖ ⥤ GrpCat)
    (r : (F ⋙ forget _).RepresentableBy X) (s : (H ⋙ forget _).RepresentableBy Y) (n : F ⟶ H) :
    groupOfRepresentation X F r ⟶ groupOfRepresentation Y H s := by
  letI := GrpObj.ofRepresentableBy X F r
  letI := GrpObj.ofRepresentableBy Y H s
  exact yonedaGrpFullyFaithful.preimage
    ((yonedaGrpObjIsoOfRepresentableBy X F r).hom ≫ n ≫
      (yonedaGrpObjIsoOfRepresentableBy Y H s).inv)

/-- The represented group morphism retains the original natural homomorphism on every test object. -/
private theorem groupMapOfRepresentations_points {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X Y : C) (F H : Cᵒᵖ ⥤ GrpCat)
    (r : (F ⋙ forget _).RepresentableBy X) (s : (H ⋙ forget _).RepresentableBy Y) (n : F ⟶ H)
    (A : C) (a : A ⟶ X) :
    s.homEquiv (a ≫ (groupMapOfRepresentations X Y F H r s n).hom.hom) =
      (n.app (op A)).hom (r.homEquiv a) := by
  unfold groupMapOfRepresentations
  letI := GrpObj.ofRepresentableBy X F r
  letI := GrpObj.ofRepresentableBy Y H s
  let m : yonedaGrp.obj (groupOfRepresentation X F r) ⟶
      yonedaGrp.obj (groupOfRepresentation Y H s) :=
    (yonedaGrpObjIsoOfRepresentableBy X F r).hom ≫ n ≫
    (yonedaGrpObjIsoOfRepresentableBy Y H s).inv
  have h := yonedaGrpFullyFaithful.map_preimage m
  have ha := congrArg (fun tr => (tr.app (op A)).hom a) h
  change a ≫ (yonedaGrpFullyFaithful.preimage m).hom.hom =
    s.homEquiv.symm ((n.app (op A)).hom (r.homEquiv a)) at ha
  exact (congrArg s.homEquiv ha).trans (s.homEquiv.apply_symm_apply _)

/-- A universal-point classification determines the underlying morphism of represented groups. -/
private theorem groupMapOfRepresentations_hom_eq {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (X Y : C) (F H : Cᵒᵖ ⥤ GrpCat)
    (r : (F ⋙ forget _).RepresentableBy X) (s : (H ⋙ forget _).RepresentableBy Y) (n : F ⟶ H)
    (j : X ⟶ Y) (hj : (s.homEquiv (X := X)) j = (n.app (op X)).hom ((r.homEquiv (X := X)) (𝟙 X))) :
    (groupMapOfRepresentations X Y F H r s n).hom.hom = j := by
  apply (s.homEquiv (X := X)).injective
  have h := groupMapOfRepresentations_points X Y F H r s n X (𝟙 X)
  exact (congrArg (s.homEquiv (X := X)) (Category.id_comp _)).symm.trans (h.trans hj.symm)

variable {k : Type u} [CommRing k] {sig : Signature.{u}}
variable (P : AffineLawPresentation k sig) (rank : sig.SortType → ℕ)
variable {T : Scheme.{u}} {b : T ⟶ Spec (CommRingCat.of k)}

/-- The full automorphism functor uses the original realization pullback on every slice test. -/
def representedAutomorphismFunctor (E : SchemeRealization P rank b) : (Over T)ᵒᵖ ⥤ GrpCat where
  obj A := GrpCat.of (Aut ((schemeRealizationPullback P rank b A.unop.hom).obj E))
  map f := GrpCat.ofHom
    { toFun := pullRealizationIsoOver P rank E E f.unop
      map_one' := pullRealizationIsoOver_refl P rank E f.unop
      map_mul' := fun a c => pullRealizationIsoOver_trans P rank E E E f.unop c a }
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    exact pullRealizationIsoOver_identityTest P rank E E A.unop.hom a
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    exact pullRealizationIsoOver_compTest P rank E E f.unop g.unop a

/-- The actual test-point classifier, held opaque to protect naturality elaboration. -/
@[irreducible] def automorphismTestPoints (E : SchemeRealization P rank b) (A : Over T) :
    (A ⟶ realizationIsoScheme P rank E E) ≃
      Aut ((schemeRealizationPullback P rank b A.hom).obj E) :=
  realizationIsoSchemePoints P rank E E A.hom

/-- The protected classifier is the original actual test-point equivalence. -/
private theorem automorphismTestPoints_eq_native (E : SchemeRealization P rank b) (A : Over T) :
    automorphismTestPoints P rank E A = realizationIsoSchemePoints P rank E E A.hom := by
  unfold automorphismTestPoints
  rfl

/-- Naturality of the protected actual test-point classifier. -/
theorem automorphismTestPoints_natural (E : SchemeRealization P rank b)
    {A B : Over T} (f : A ⟶ B) (a : B ⟶ realizationIsoScheme P rank E E) :
    automorphismTestPoints P rank E A (f ≫ a) =
      pullRealizationIsoOver P rank E E f (automorphismTestPoints P rank E B a) := by
  have h := realizationIsoSchemePoints_natural P rank E E (g := B.hom) (g' := A.hom) f a
  calc
    automorphismTestPoints P rank E A (f ≫ a) =
        realizationIsoSchemePoints P rank E E A.hom (f ≫ a) :=
      congrArg (fun e => e (f ≫ a)) (automorphismTestPoints_eq_native P rank E A)
    _ = pullRealizationIsoOver P rank E E f
        (realizationIsoSchemePoints P rank E E B.hom a) := h
    _ = pullRealizationIsoOver P rank E E f (automorphismTestPoints P rank E B a) :=
      congrArg (pullRealizationIsoOver P rank E E f)
        (congrArg (fun e => e a) (automorphismTestPoints_eq_native P rank E B)).symm


/-- The actual affine isomorphism scheme represents the entire automorphism functor naturally. -/
def representedAutomorphismRepresentation (E : SchemeRealization P rank b) :
    (representedAutomorphismFunctor P rank E ⋙ forget _).RepresentableBy
      (realizationIsoScheme P rank E E) where
  homEquiv {X} := automorphismTestPoints P rank E X
  homEquiv_comp f a := automorphismTestPoints_natural P rank E f a

/-- The representation record retains the protected actual automorphism point equivalence. -/
private theorem representedAutomorphismRepresentation_homEquiv (E : SchemeRealization P rank b) (A : Over T) :
    (representedAutomorphismRepresentation P rank E).homEquiv (X := A) = automorphismTestPoints P rank E A := rfl

/-- Section 6.4's actual affine automorphism group over the realization's base. -/
def representedAutomorphismGroup (E : SchemeRealization P rank b) : Grp (Over T) :=
  groupOfRepresentation (realizationIsoScheme P rank E E)
    (representedAutomorphismFunctor P rank E) (representedAutomorphismRepresentation P rank E)


/-- Every test point of the group is an actual structure-preserving automorphism. -/
def representedAutomorphismPoints (E : SchemeRealization P rank b) {U : Scheme.{u}} (f : U ⟶ T) :
    (Over.mk f ⟶ (representedAutomorphismGroup P rank E).X) ≃
      Aut ((schemeRealizationPullback P rank b f).obj E) :=
  automorphismTestPoints P rank E (Over.mk f)

/-- The protected automorphism classifier agrees with the actual isomorphism-scheme classifier. -/
theorem representedAutomorphismPoints_eq (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    representedAutomorphismPoints P rank E f = realizationIsoSchemePoints P rank E E f := by
  unfold representedAutomorphismPoints automorphismTestPoints
  rfl

/-- The automorphism classifier preserves actual composition, with the standard `Aut` multiplication. -/
@[irreducible] def representedAutomorphismPointsMulEquiv (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    (Over.mk f ⟶ (representedAutomorphismGroup P rank E).X) ≃*
      Aut ((schemeRealizationPullback P rank b f).obj E) :=
  groupRepresentationPoints (realizationIsoScheme P rank E E)
    (representedAutomorphismFunctor P rank E)
      (representedAutomorphismRepresentation P rank E) (Over.mk f)

/-- The multiplicative classifier has exactly the protected actual point equivalence as its underlying bijection. -/
theorem representedAutomorphismPointsMulEquiv_toEquiv (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    (representedAutomorphismPointsMulEquiv P rank E f).toEquiv = representedAutomorphismPoints P rank E f := by
  unfold representedAutomorphismPointsMulEquiv representedAutomorphismPoints groupRepresentationPoints
  rfl

/-- The automorphism scheme is affine over the original realization base. -/
theorem representedAutomorphismGroup_affine (E : SchemeRealization P rank b) :
    IsAffineHom (representedAutomorphismGroup P rank E).X.hom :=
  realizationIsoScheme_affine P rank E E

/-- The represented automorphism classifier is natural for all morphisms of slice tests. -/
theorem representedAutomorphismPoints_natural (E : SchemeRealization P rank b)
    {U V : Scheme.{u}} {f : U ⟶ T} {g : V ⟶ T}
    (t : Over.mk g ⟶ Over.mk f)
    (a : Over.mk f ⟶ (representedAutomorphismGroup P rank E).X) :
    representedAutomorphismPoints P rank E g (t ≫ a) =
      pullRealizationIsoOver P rank E E t (representedAutomorphismPoints P rank E f a) :=
  automorphismTestPoints_natural P rank E t a

/-- The represented automorphism classifier sends group-object multiplication to actual automorphism multiplication. -/
theorem representedAutomorphismPoints_mul (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T)
    (a c : Over.mk f ⟶ (representedAutomorphismGroup P rank E).X) :
    representedAutomorphismPoints P rank E f
      (CartesianMonoidalCategory.lift a c ≫ MonObj.mul) =
      representedAutomorphismPoints P rank E f a * representedAutomorphismPoints P rank E f c := by
  have h := (representedAutomorphismPointsMulEquiv P rank E f).map_mul a c
  change (representedAutomorphismPointsMulEquiv P rank E f).toEquiv (a * c) =
    (representedAutomorphismPointsMulEquiv P rank E f).toEquiv a *
      (representedAutomorphismPointsMulEquiv P rank E f).toEquiv c at h
  rw [representedAutomorphismPointsMulEquiv_toEquiv] at h
  exact h


section CarrierGeometry

variable {X Y Z : Scheme.{u}}

/-- The carrier-only primitive signature retains the original sorts and has no primitive operations. -/
def carrierOnlySignature (S : Type u) : Signature.{u} where
  SortType := S
  Total := PEmpty
  Rel := PEmpty
  Partial := PEmpty
  Quantity := PEmpty
  totalArity := PEmpty.elim
  relInputs := PEmpty.elim
  partialArity := PEmpty.elim
  quantityArity := PEmpty.elim

/-- The original carrier sheaves, regarded as an actual primitive structure with empty operation families. -/
def carrierOnlyStructure {S : Type u} (M : S → X.Modules) :
    SchemeTensorStructure X (carrierOnlySignature S) where
  carrier := M
  total := fun o => PEmpty.elim o
  quantity := fun q => PEmpty.elim q

/-- Isomorphisms of an empty-primitive structure are precisely the family of actual carrier isomorphisms. -/
def carrierOnlyIsoEquiv {S : Type u}
    (A B : SchemeTensorStructure X (carrierOnlySignature S)) :
    (A ≅ B) ≃ (∀ s, A.carrier s ≅ B.carrier s) where
  toFun e s :=
    { hom := e.hom.onSort s
      inv := e.inv.onSort s
      hom_inv_id := congrArg (fun m : A ⟶ A => m.onSort s) e.hom_inv_id
      inv_hom_id := congrArg (fun m : B ⟶ B => m.onSort s) e.inv_hom_id }
  invFun a :=
    { hom := { onSort := fun s => (a s).hom
               preservesTotal := fun o => PEmpty.elim o
               preservesQuantity := fun q => PEmpty.elim q }
      inv := { onSort := fun s => (a s).inv
               preservesTotal := fun o => PEmpty.elim o
               preservesQuantity := fun q => PEmpty.elim q }
      hom_inv_id := SchemeTensorStructure.Hom.ext (fun s => (a s).hom_inv_id)
      inv_hom_id := SchemeTensorStructure.Hom.ext (fun s => (a s).inv_hom_id) }
  left_inv e := by apply Iso.ext; apply SchemeTensorStructure.Hom.ext; intro s; rfl
  right_inv a := by funext s; apply Iso.ext; rfl

/-- The actual structure-isomorphism pullback is strictly identity on an identity slice test. -/
private theorem pullStructureTestIso_id (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) (f : Y ⟶ X)
    (e : pullStructure f E hE ≅ pullStructure f F hF) :
    pullStructureTestIso E F hE hF (𝟙 (Over.mk f)) e = e := by
  have h := structureIsoSchemePoints_natural E F hE hF (𝟙 (Over.mk f))
    ((structureIsoSchemePoints E F hE hF f).symm e)
  simpa only [Category.id_comp, Equiv.apply_symm_apply] using h.symm

/-- The actual structure-isomorphism pullback composes strictly on arbitrary slice tests. -/
private theorem pullStructureTestIso_comp (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s))
    {W : Scheme.{u}} {f : Y ⟶ X} {g : Z ⟶ X} {h : W ⟶ X}
    (t : Over.mk g ⟶ Over.mk f) (v : Over.mk h ⟶ Over.mk g)
    (e : pullStructure f E hE ≅ pullStructure f F hF) :
    pullStructureTestIso E F hE hF (v ≫ t) e =
      pullStructureTestIso E F hE hF v (pullStructureTestIso E F hE hF t e) := by
  let a := (structureIsoSchemePoints E F hE hF f).symm e
  have ht := structureIsoSchemePoints_natural E F hE hF t a
  have hv := structureIsoSchemePoints_natural E F hE hF v (t ≫ a)
  have hvt := structureIsoSchemePoints_natural E F hE hF (v ≫ t) a
  simp only [a, Equiv.apply_symm_apply] at ht hvt
  rw [Category.assoc] at hvt
  exact hvt.symm.trans (hv.trans (congrArg (pullStructureTestIso E F hE hF v) ht))

/-- The primitive-structure automorphism functor retains all actual test-scheme pullbacks. -/
private def structureAutomorphismFunctor (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) : (Over X)ᵒᵖ ⥤ GrpCat where
  obj A := GrpCat.of (Aut (pullStructure A.unop.hom E hE))
  map f := GrpCat.ofHom
    { toFun := pullStructureTestIso E E hE hE f.unop
      map_one' := by
        apply Iso.ext
        apply SchemeTensorStructure.Hom.ext
        intro s
        rw [pullStructureTestIso_onSort]
        exact homMapPullbackOver_id f.unop (E.carrier s)
      map_mul' := by
        intro a c
        apply Iso.ext
        apply SchemeTensorStructure.Hom.ext
        intro s
        simp only [Aut.Aut_mul_def, Iso.trans_hom, SchemeTensorStructure.comp_onSort]
        rw [pullStructureTestIso_onSort, pullStructureTestIso_onSort, pullStructureTestIso_onSort]
        exact homMapPullbackOver_comp f.unop (c.hom.onSort s) (a.hom.onSort s) }
  map_id A := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    exact pullStructureTestIso_id E E hE hE A.unop.hom a
  map_comp f g := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    exact pullStructureTestIso_comp E E hE hE f.unop g.unop a

/-- Protected structure-automorphism test classifier for the carrier group construction. -/
@[irreducible] private def structureAutomorphismTestPoints (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (A : Over X) :
    (A ⟶ structureIsoScheme E E hE hE) ≃ Aut (pullStructure A.hom E hE) :=
  structureIsoSchemePoints E E hE hE A.hom

/-- The protected structure classifier is the original actual isomorphism-scheme point equivalence. -/
private theorem structureAutomorphismTestPoints_eq_native (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (A : Over X) :
    structureAutomorphismTestPoints E hE A = structureIsoSchemePoints E E hE hE A.hom := by
  unfold structureAutomorphismTestPoints
  rfl

/-- Naturality of the protected structure-automorphism classifier. -/
private theorem structureAutomorphismTestPoints_natural (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) {A B : Over X}
    (f : A ⟶ B) (a : B ⟶ structureIsoScheme E E hE hE) :
    structureAutomorphismTestPoints E hE A (f ≫ a) =
      pullStructureTestIso E E hE hE f (structureAutomorphismTestPoints E hE B a) := by
  have h := structureIsoSchemePoints_natural E E hE hE (g := B.hom) (g' := A.hom) f a
  calc
    structureAutomorphismTestPoints E hE A (f ≫ a) =
        structureIsoSchemePoints E E hE hE A.hom (f ≫ a) :=
      congrArg (fun e => e (f ≫ a)) (structureAutomorphismTestPoints_eq_native E hE A)
    _ = pullStructureTestIso E E hE hE f (structureIsoSchemePoints E E hE hE B.hom a) := h
    _ = pullStructureTestIso E E hE hE f (structureAutomorphismTestPoints E hE B a) :=
      congrArg (pullStructureTestIso E E hE hE f)
        (congrArg (fun e => e a) (structureAutomorphismTestPoints_eq_native E hE B)).symm


/-- The actual affine isomorphism equation scheme represents structure automorphisms naturally. -/
private def structureAutomorphismRepresentation (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) :
    (structureAutomorphismFunctor E hE ⋙ forget _).RepresentableBy
      (structureIsoScheme E E hE hE) where
  homEquiv {A} := structureAutomorphismTestPoints E hE A
  homEquiv_comp f a := structureAutomorphismTestPoints_natural E hE f a

/-- The representation record retains the protected actual primitive-structure point equivalence. -/
private theorem structureAutomorphismRepresentation_homEquiv (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (A : Over X) :
    (structureAutomorphismRepresentation E hE).homEquiv (X := A) =
      structureAutomorphismTestPoints E hE A := rfl

/-- The actual product of the carrier automorphism groups is represented by the empty-primitive isomorphism scheme. -/
def representedCarrierAutomorphismGroup (E : SchemeRealization P rank b) : Grp (Over T) :=
  groupOfRepresentation
    (structureIsoScheme (carrierOnlyStructure E.obj.carrier) (carrierOnlyStructure E.obj.carrier)
      (fun s => (E.property.1 s).1) (fun s => (E.property.1 s).1))
    (structureAutomorphismFunctor (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1))
    (structureAutomorphismRepresentation (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1))


/-- Every test point of the ambient group is exactly a family of actual carrier automorphisms. -/
def representedCarrierAutomorphismPoints (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    (Over.mk f ⟶ (representedCarrierAutomorphismGroup P rank E).X) ≃
      (∀ s, Aut ((Scheme.Modules.pullback f).obj (E.obj.carrier s))) :=
  (structureAutomorphismTestPoints (carrierOnlyStructure E.obj.carrier)
    (fun s => (E.property.1 s).1) (Over.mk f)).trans (carrierOnlyIsoEquiv _ _)

/-- The carrier-only isomorphism classifier preserves the product of the actual carrier groups. -/
private def carrierOnlyAutMulEquiv {S : Type u}
    (A : SchemeTensorStructure X (carrierOnlySignature S)) :
    Aut A ≃* (∀ s, Aut (A.carrier s)) where
  toEquiv := carrierOnlyIsoEquiv A A
  map_mul' a c := by funext s; apply Iso.ext; rfl

/-- The ambient carrier-group classifier preserves multiplication on every test scheme. -/
@[irreducible] def representedCarrierAutomorphismPointsMulEquiv (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    (Over.mk f ⟶ (representedCarrierAutomorphismGroup P rank E).X) ≃*
      (∀ s, Aut ((Scheme.Modules.pullback f).obj (E.obj.carrier s))) := by
  let C := carrierOnlyStructure E.obj.carrier
  let hE := fun s => (E.property.1 s).1
  let X := structureIsoScheme C C hE hE
  let F := structureAutomorphismFunctor C hE
  let r := structureAutomorphismRepresentation C hE
  letI := GrpObj.ofRepresentableBy X F r
  let m := groupRepresentationPoints X F r (Over.mk f)
  exact m.trans (carrierOnlyAutMulEquiv _)

/-- The ambient multiplicative classifier retains exactly the actual carrier point bijection. -/
theorem representedCarrierAutomorphismPointsMulEquiv_toEquiv (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    (representedCarrierAutomorphismPointsMulEquiv P rank E f).toEquiv =
      representedCarrierAutomorphismPoints P rank E f := by
  unfold representedCarrierAutomorphismPointsMulEquiv representedCarrierAutomorphismPoints groupRepresentationPoints
  rfl

/-- The ambient group classifier agrees with the actual empty-primitive equation classifier. -/
theorem representedCarrierAutomorphismPoints_eq (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    representedCarrierAutomorphismPoints P rank E f =
      (structureIsoSchemePoints (carrierOnlyStructure E.obj.carrier)
        (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1)
          (fun s => (E.property.1 s).1) f).trans (carrierOnlyIsoEquiv _ _) := by
  unfold representedCarrierAutomorphismPoints structureAutomorphismTestPoints
  rfl

/-- Forgetting primitive preservation retains both actual carrier directions of an automorphism. -/
def realizationAutCarrierIso (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T)
    (a : Aut ((schemeRealizationPullback P rank b f).obj E)) :
    Aut (pullStructure f (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1)) where
  hom := { onSort := a.hom.hom.onSort
           preservesTotal := fun o => PEmpty.elim o
           preservesQuantity := fun q => PEmpty.elim q }
  inv := { onSort := a.inv.hom.onSort
           preservesTotal := fun o => PEmpty.elim o
           preservesQuantity := fun q => PEmpty.elim q }
  hom_inv_id := SchemeTensorStructure.Hom.ext fun s =>
    congrArg (fun m => m.hom.onSort s) a.hom_inv_id
  inv_hom_id := SchemeTensorStructure.Hom.ext fun s =>
    congrArg (fun m => m.hom.onSort s) a.inv_hom_id

/-- Forgetting the operations of an actual primitive-structure automorphism retains its carrier isomorphisms. -/
private def structureAutCarrierIso (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) {U : Scheme.{u}} (f : U ⟶ X)
    (a : Aut (pullStructure f E hE)) :
    Aut (pullStructure f (carrierOnlyStructure E.carrier) hE) where
  hom := { onSort := a.hom.onSort
           preservesTotal := fun o => PEmpty.elim o
           preservesQuantity := fun q => PEmpty.elim q }
  inv := { onSort := a.inv.onSort
           preservesTotal := fun o => PEmpty.elim o
           preservesQuantity := fun q => PEmpty.elim q }
  hom_inv_id := SchemeTensorStructure.Hom.ext fun s =>
    congrArg (fun m => m.onSort s) a.hom_inv_id
  inv_hom_id := SchemeTensorStructure.Hom.ext fun s =>
    congrArg (fun m => m.onSort s) a.inv_hom_id

/-- A generic actual parameter map forgets primitive preservation before any concrete scheme is substituted. -/
@[irreducible] private def structureCarrierForgetHom (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (A : Over X)
    (v : A ⟶ structureIsoScheme E E hE hE) :
    A ⟶ structureIsoScheme (carrierOnlyStructure E.carrier) (carrierOnlyStructure E.carrier) hE hE :=
  (structureAutomorphismTestPoints (carrierOnlyStructure E.carrier) hE A).symm
    (structureAutCarrierIso E hE A.hom (structureAutomorphismTestPoints E hE A v))

/-- The generic actual forgetful parameter map classifies precisely the original carrier maps. -/
private theorem structureCarrierForgetHom_classifies (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (A : Over X)
    (v : A ⟶ structureIsoScheme E E hE hE) :
    structureAutomorphismTestPoints (carrierOnlyStructure E.carrier) hE A
      (structureCarrierForgetHom E hE A v) =
      structureAutCarrierIso E hE A.hom (structureAutomorphismTestPoints E hE A v) := by
  unfold structureCarrierForgetHom
  exact (structureAutomorphismTestPoints (carrierOnlyStructure E.carrier) hE A).apply_symm_apply _

/-- Actual carrier forgetting commutes with every slice-test pullback. -/
private theorem structureAutCarrierIso_pull (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    {U V : Scheme.{u}} {f : U ⟶ X} {g : V ⟶ X}
    (t : Over.mk g ⟶ Over.mk f) (e : Aut (pullStructure f E hE)) :
    pullStructureTestIso (carrierOnlyStructure E.carrier) (carrierOnlyStructure E.carrier) hE hE t
      (structureAutCarrierIso E hE f e) =
      structureAutCarrierIso E hE g (pullStructureTestIso E E hE hE t e) := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  rw [pullStructureTestIso_onSort]
  exact (pullStructureTestIso_onSort E E hE hE t e s).symm

/-- The generic forgetful parameter map retains all actual points naturally. -/
private theorem structureCarrierForgetHom_points (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (A : Over X)
    (v : A ⟶ structureIsoScheme E E hE hE) {U : Scheme.{u}} (f : U ⟶ X) (a : Over.mk f ⟶ A) :
    structureAutomorphismTestPoints (carrierOnlyStructure E.carrier) hE (Over.mk f)
      (a ≫ structureCarrierForgetHom E hE A v) =
      structureAutCarrierIso E hE f (structureAutomorphismTestPoints E hE (Over.mk f) (a ≫ v)) := by
  let t := testMorphismOfPoint A a
  have hc := structureAutomorphismTestPoints_natural (carrierOnlyStructure E.carrier) hE t
    (structureCarrierForgetHom E hE A v)
  have he := structureAutomorphismTestPoints_natural E hE t v
  exact hc.trans ((congrArg (pullStructureTestIso (carrierOnlyStructure E.carrier)
    (carrierOnlyStructure E.carrier) hE hE t) (structureCarrierForgetHom_classifies E hE A v)).trans
      ((structureAutCarrierIso_pull E hE t _).trans
        (congrArg (structureAutCarrierIso E hE f) he.symm)))

/-- The actual parameter-scheme morphism forgetting primitive preservation. -/
def representedAutomorphismInclusionHom (E : SchemeRealization P rank b) :
    (representedAutomorphismGroup P rank E).X ⟶ (representedCarrierAutomorphismGroup P rank E).X :=
  structureCarrierForgetHom E.obj (fun s => (E.property.1 s).1) (realizationIsoScheme P rank E E) (𝟙 _)

/-- Forgetting primitive preservation is a homomorphism into the product of carrier automorphism groups. -/
def realizationAutCarriersHom (E : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) :
    Aut ((schemeRealizationPullback P rank b f).obj E) →*
      (∀ s, Aut ((Scheme.Modules.pullback f).obj (E.obj.carrier s))) where
  toFun a s :=
    { hom := a.hom.hom.onSort s
      inv := a.inv.hom.onSort s
      hom_inv_id := congrArg (fun m => m.hom.onSort s) a.hom_inv_id
      inv_hom_id := congrArg (fun m => m.hom.onSort s) a.inv_hom_id }
  map_one' := by funext s; apply Iso.ext; rfl
  map_mul' a c := by funext s; apply Iso.ext; rfl

/-- The carrier-forgetting homomorphism on native automorphism functors. -/
private def realizationCarrierIsoHom (E : SchemeRealization P rank b) (A : Over T) :
    Aut ((schemeRealizationPullback P rank b A.hom).obj E) →*
      Aut (pullStructure A.hom (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1)) where
  toFun := realizationAutCarrierIso P rank E A.hom
  map_one' := by apply Iso.ext; apply SchemeTensorStructure.Hom.ext; intro s; rfl
  map_mul' a c := by apply Iso.ext; apply SchemeTensorStructure.Hom.ext; intro s; rfl

/-- The actual carrier-forgetting homomorphism is natural under all slice-test pullbacks. -/
private def realizationCarrierIsoNat (E : SchemeRealization P rank b) :
    representedAutomorphismFunctor P rank E ⟶
      structureAutomorphismFunctor (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1) where
  app A := GrpCat.ofHom (realizationCarrierIsoHom P rank E A.unop)
  naturality {A B} f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro a
    apply Iso.ext
    apply SchemeTensorStructure.Hom.ext
    intro s
    change (pullRealizationIsoOver P rank E E f.unop a).hom.hom.onSort s =
      (pullStructureTestIso (carrierOnlyStructure E.obj.carrier) (carrierOnlyStructure E.obj.carrier)
        (fun s => (E.property.1 s).1) (fun s => (E.property.1 s).1) f.unop
        (realizationAutCarrierIso P rank E A.unop.hom a)).hom.onSort s
    rw [pullRealizationIsoOver_onSort, pullStructureTestIso_onSort]
    rfl

/-- The natural homomorphism's value is the original carrier-forgetting actual isomorphism. -/
private theorem realizationCarrierIsoNat_apply (E : SchemeRealization P rank b) (A : Over T)
    (a : Aut ((schemeRealizationPullback P rank b A.hom).obj E)) :
    ((realizationCarrierIsoNat P rank E).app (op A)).hom a =
      realizationAutCarrierIso P rank E A.hom a := rfl

/-- The actual realization classifier and primitive-structure classifier give the same carrier isomorphism. -/
private theorem realizationCarrierIso_classifiers (E : SchemeRealization P rank b)
    (A : Over T) (a : A ⟶ realizationIsoScheme P rank E E) :
    realizationAutCarrierIso P rank E A.hom (automorphismTestPoints P rank E A a) =
      structureAutCarrierIso E.obj (fun s => (E.property.1 s).1) A.hom
        (structureAutomorphismTestPoints E.obj (fun s => (E.property.1 s).1) A a) := by
  apply Iso.ext
  apply SchemeTensorStructure.Hom.ext
  intro s
  let hE := fun s => (E.property.1 s).1
  have h1 := congrArg (fun e : (A ⟶ realizationIsoScheme P rank E E) ≃
      Aut ((schemeRealizationPullback P rank b A.hom).obj E) => (e a).hom.hom.onSort s)
    (automorphismTestPoints_eq_native P rank E A)
  have h2 := congrArg (fun e : (A ⟶ structureIsoScheme E.obj E.obj hE hE) ≃
      Aut (pullStructure A.hom E.obj hE) => (e a).hom.onSort s)
    (structureAutomorphismTestPoints_eq_native E.obj hE A)
  exact h1.trans ((realizationIsoSchemePoints_onSort P rank E E A.hom a s).trans h2.symm)

/-- Section 6.4's actual morphism of group schemes forgetting primitive-operation preservation. -/
def representedAutomorphismInclusion (E : SchemeRealization P rank b) :
    representedAutomorphismGroup P rank E ⟶ representedCarrierAutomorphismGroup P rank E :=
  groupMapOfRepresentations _ _ _ _ (representedAutomorphismRepresentation P rank E)
    (structureAutomorphismRepresentation (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1))
    (realizationCarrierIsoNat P rank E)

/-- The represented group morphism has exactly the constructed underlying parameter-scheme map. -/
theorem representedAutomorphismInclusion_hom (E : SchemeRealization P rank b) :
    (representedAutomorphismInclusion P rank E).hom.hom =
      representedAutomorphismInclusionHom P rank E := by
  let S := realizationIsoScheme P rank E E
  let hE := fun s => (E.property.1 s).1
  let C := carrierOnlyStructure E.obj.carrier
  let r := representedAutomorphismRepresentation P rank E
  let q := structureAutomorphismRepresentation C hE
  let n := realizationCarrierIsoNat P rank E
  have hj : (q.homEquiv (X := S)) (representedAutomorphismInclusionHom P rank E) =
      (n.app (op S)).hom ((r.homEquiv (X := S)) (𝟙 S)) := by
    calc
      (q.homEquiv (X := S)) (representedAutomorphismInclusionHom P rank E) =
          structureAutomorphismTestPoints C hE S (representedAutomorphismInclusionHom P rank E) :=
        congrArg (fun e => e (representedAutomorphismInclusionHom P rank E))
          (structureAutomorphismRepresentation_homEquiv C hE S)
      _ = structureAutCarrierIso E.obj hE S.hom (structureAutomorphismTestPoints E.obj hE S (𝟙 S)) :=
        structureCarrierForgetHom_classifies E.obj hE S (𝟙 S)
      _ = realizationAutCarrierIso P rank E S.hom (automorphismTestPoints P rank E S (𝟙 S)) :=
        (realizationCarrierIso_classifiers P rank E S (𝟙 S)).symm
      _ = (n.app (op S)).hom (automorphismTestPoints P rank E S (𝟙 S)) :=
        (realizationCarrierIsoNat_apply P rank E S _).symm
      _ = (n.app (op S)).hom ((r.homEquiv (X := S)) (𝟙 S)) :=
        congrArg (fun a => (n.app (op S)).hom a)
          (congrArg (fun e => e (𝟙 S)) (representedAutomorphismRepresentation_homEquiv P rank E S)).symm
  exact groupMapOfRepresentations_hom_eq S _ _ _ r q n (representedAutomorphismInclusionHom P rank E) hj


/-- The inverse carrier map of the realization classifier is its original structure-isomorphism inverse. -/
private theorem realizationIsoSchemePoints_inv_onSort (E F : SchemeRealization P rank b)
    {U : Scheme.{u}} (f : U ⟶ T) (a : Over.mk f ⟶ realizationIsoScheme P rank E F) (s) :
    (realizationIsoSchemePoints P rank E F f a).inv.hom.onSort s =
      (structureIsoSchemePoints E.obj F.obj (fun s => (E.property.1 s).1)
        (fun s => (F.property.1 s).1) f a).inv.onSort s := rfl

/-- The actual isomorphism-equation inclusion is a closed immersion for arbitrary small operation families. -/
private theorem structureIsoInclusion_closed (E F : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s))
    (hF : ∀ s, IsFiniteLocallyFreeModule (F.carrier s)) :
    IsClosedImmersion (structureIsoInclusion E F hE hF).left := by
  change IsClosedImmersion (structureIsoClosedSpace E F hE hF).hom
  unfold structureIsoClosedSpace
  apply moduleMapFamilyZeroSpace_closed

/-- The generic carrier-forgetting map lies over the same original pair of Hom-bundle coordinates. -/
private theorem structureCarrierForgetHom_raw (E : SchemeTensorStructure X sig)
    (hE : ∀ s, IsFiniteLocallyFreeModule (E.carrier s)) (A : Over X)
    (v : A ⟶ structureIsoScheme E E hE hE) :
    structureCarrierForgetHom E hE A v ≫
      structureIsoInclusion (carrierOnlyStructure E.carrier) (carrierOnlyStructure E.carrier) hE hE =
      v ≫ structureIsoInclusion E E hE hE := by
  let C := carrierOnlyStructure E.carrier
  have h := structureCarrierForgetHom_classifies E hE A v
  have hn := (congrArg (fun e => e (structureCarrierForgetHom E hE A v))
    (structureAutomorphismTestPoints_eq_native C hE A)).symm.trans
      (h.trans (congrArg (structureAutCarrierIso E hE A.hom)
        (congrArg (fun e => e v) (structureAutomorphismTestPoints_eq_native E hE A))))
  apply (carrierPairSchemePoints E E hE hE A.hom).injective
  apply Prod.ext
  · funext s
    change (structureIsoSchemePoints C C hE hE A.hom (structureCarrierForgetHom E hE A v)).hom.onSort s =
      (structureIsoSchemePoints E E hE hE A.hom v).hom.onSort s
    exact congrArg (fun e : Aut (pullStructure A.hom C hE) => e.hom.onSort s) hn
  · funext s
    change (structureIsoSchemePoints C C hE hE A.hom (structureCarrierForgetHom E hE A v)).inv.onSort s =
      (structureIsoSchemePoints E E hE hE A.hom v).inv.onSort s
    exact congrArg (fun e : Aut (pullStructure A.hom C hE) => e.inv.onSort s) hn

/-- The actual subgroup map fits the closed inverse-equation schemes over the same raw Hom product. -/
theorem representedAutomorphismInclusionHom_raw (E : SchemeRealization P rank b) :
    representedAutomorphismInclusionHom P rank E ≫
      structureIsoInclusion (carrierOnlyStructure E.obj.carrier)
        (carrierOnlyStructure E.obj.carrier) (fun s => (E.property.1 s).1)
          (fun s => (E.property.1 s).1) =
      structureIsoInclusion E.obj E.obj (fun s => (E.property.1 s).1)
        (fun s => (E.property.1 s).1) := by
  have h := structureCarrierForgetHom_raw E.obj (fun s => (E.property.1 s).1)
    (realizationIsoScheme P rank E E) (𝟙 _)
  exact h.trans (Category.id_comp _)


/-- Arbitrary small primitive-operation families cut out the actual closed subgroup of carrier automorphisms. -/
theorem representedAutomorphismInclusionHom_closed (E : SchemeRealization P rank b) :
    IsClosedImmersion (representedAutomorphismInclusionHom P rank E).left := by
  let C := carrierOnlyStructure E.obj.carrier
  let hE := fun s => (E.property.1 s).1
  let q := structureIsoInclusion C C hE hE
  haveI : IsClosedImmersion q.left := structureIsoInclusion_closed C C hE hE
  haveI : IsClosedImmersion ((representedAutomorphismInclusionHom P rank E).left ≫ q.left) := by
    change IsClosedImmersion ((representedAutomorphismInclusionHom P rank E ≫ q).left)
    rw [representedAutomorphismInclusionHom_raw]
    exact structureIsoInclusion_closed E.obj E.obj hE hE
  exact IsClosedImmersion.of_comp_isClosedImmersion _ q.left

end CarrierGeometry

end

end SHIGURE.RealizationFamilies.Quotient
