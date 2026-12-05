import Formal.SHIGURE.Part3.SemanticChanges.TensorDeclarationContexts

/-! # Chosen tensor representatives on ordered declaration contexts

Section 7.1 fixes the actual representative and every chosen comparison tree.
The context order below retains all these supports, including an arbitrary
indexed family of identifications. Its action uses the native tensor model
pullback and scalar extension, on objects and every linear model map.

## Implementation notes

Identifications are primitive indexed data, separate from their support condition.
The subtype order compares the original context families pointwise. No new proof
of a canonical identity or composite is included in the support condition:
`restricted_exists` already restricts the original unit and composition trees.
A small quotient bridge exposes the existing native model action, whose internal
quotient bridge is private, so that context squares can be used on model maps.
-/

open CategoryTheory
universe u j h x
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]

/-- Section 7.1 primitive identification choices, retaining their original indices
and endpoints; the witnesses are written derivations, not semantic conclusions. -/
structure ChosenIdentifications (D : ChosenInterpretations k J) where
  /-- The original identification index type. -/
  Index : Type x
  /-- Source index of the two original representatives. -/
  source : Index → J
  /-- Target index of the two original representatives. -/
  target : Index → J
  /-- The first specified representative at these endpoints. -/
  left (a : Index) : Interpretation (D.presentation (source a)) (D.presentation (target a))
  /-- The second specified representative at these endpoints. -/
  right (a : Index) : Interpretation (D.presentation (source a)) (D.presentation (target a))
  /-- The actual chosen comparison trees on all primitives. -/
  witness (a : Index) : ComparisonWitness (left a) (right a)

variable {D : ChosenInterpretations k J} (A : ChosenIdentifications D)

/-- All Section 7.1 contexts retain the given representatives, units, composites,
and every original identification tree and both of its representatives. -/
abbrev ChosenContextFamily :=
  {U : ∀ i, Context (D.presentation i) // D.Closed U ∧ ∀ a : A.Index,
    Supported (A.left a) (U (A.source a)) (U (A.target a)) ∧
    Supported (A.right a) (U (A.source a)) (U (A.target a)) ∧
    ComparisonSupported (A.witness a) (U (A.source a)) (U (A.target a))}

/-- The context order is inclusion of each original declaration family. -/
instance : Preorder (ChosenContextFamily A) := Preorder.lift Subtype.val

/-- Public bridge from quotient theory arrows to the existing native tensor model
pullback. Well-definedness is discharged by the native interpretation-equivalence theorem. -/
def nativeModelPullback {P Q : Presentation k} (f : P ⟶ Q) (R : CommAlgCat.{u} k) :
    Models Q R ⥤ Models P R :=
  Quotient.liftOn f (fun i => modelPullback i R) (fun i l e => modelPullback_eq i l e R)

/-- Native model pullback forms a contravariant functor on actual theory arrows;
the identity and composition laws are the existing native model laws. -/
def nativeModels (R : CommAlgCat.{u} k) : (Presentation k)ᵒᵖ ⥤ Cat where
  obj P := Cat.of (Models P.unop R)
  map f := (nativeModelPullback f.unop R).toCatHom
  map_id P := Cat.ext (modelPullback_identity P.unop R)
  map_comp f g := by
    apply Cat.ext
    exact Quotient.inductionOn₂ (motive := fun a b => nativeModelPullback (a ≫ b) R =
      nativeModelPullback b R ⋙ nativeModelPullback a R) g.unop f.unop
      (fun i l => (modelPullback_comp i l R).symm)

/-- Each original object index selects an actual functor from the full admissible
context order to tensor presentations, using the native name inclusions. -/
def chosenContextTheory (i : J) : ChosenContextFamily A ⥤ Presentation k where
  obj U := (U.val i).selected
  map f := (Context.between (leOfHom f i)).arrow
  map_id U := Context.between_id (U.val i)
  map_comp f g := Context.between_comp (leOfHom f _) (leOfHom g _)

/-- Section 7.1 context restriction acts on native tensor models and every linear
model map, at each original object index and coefficient algebra. -/
def chosenContextModels (i : J) (R : CommAlgCat.{u} k) :
    (ChosenContextFamily A)ᵒᵖ ⥤ Cat :=
  (chosenContextTheory A i).op ⋙ nativeModels R

/-- The context functor's arrow is exactly the native restriction functor on all
models and arrows; this is the readout API for the preceding construction. -/
theorem chosenContextModels_map (i : J) (R : CommAlgCat.{u} k)
    {U V : (ChosenContextFamily A)ᵒᵖ} (f : U ⟶ V) :
    ((chosenContextModels A i R).map f).toFunctor =
      Context.models (leOfHom f.unop i) R := rfl

/-- Equality of actual theory arrows gives equality of native model pullbacks.
This API transports syntactic context squares to every native linear model map. -/
theorem modelPullback_of_arrow_eq {P Q : Presentation k} (i l : Interpretation P Q)
    (e : i.arrow = l.arrow) (R : CommAlgCat.{u} k) :
    modelPullback i R = modelPullback l R := modelPullback_eq i l (Quotient.exact e) R

/-- The given representative induces a natural transformation between the native
model actions on all admissible contexts. Support comes from the original chosen family. -/
def chosenRepresentativeModels {i m : J} (f : i ⟶ m) (R : CommAlgCat.{u} k) :
    chosenContextModels A m R ⟶ chosenContextModels A i R where
  app U := (modelPullback (restrictedInterpretation (D.rep f) (U.unop.val i)
    (U.unop.val m) (U.unop.property.1.representative f)) R).toCatHom
  naturality {U V} e := by
    apply Cat.ext
    let small := V.unop
    let large := U.unop
    let hi := leOfHom e.unop i
    let hm := leOfHom e.unop m
    let rsmall := restrictedInterpretation (D.rep f) (small.val i) (small.val m)
      (small.property.1.representative f)
    let rlarge := restrictedInterpretation (D.rep f) (large.val i) (large.val m)
      (large.property.1.representative f)
    change modelPullback (Context.between hm) R ⋙ modelPullback rsmall R =
      modelPullback rlarge R ⋙ modelPullback (Context.between hi) R
    calc
      _ = modelPullback ((Context.between hm).comp rsmall) R :=
        modelPullback_comp rsmall (Context.between hm) R
      _ = modelPullback (rlarge.comp (Context.between hi)) R :=
        modelPullback_of_arrow_eq _ _
          (Context.representativeSquare (D.rep f) hi hm
            (small.property.1.representative f) (large.property.1.representative f)).symm R
      _ = _ := (modelPullback_comp (Context.between hi) rlarge R).symm

/-- Actual scalar extension is natural on the full ordered context category;
the native coefficient square proves naturality on models and linear arrows. -/
def chosenCoefficientChange (i : J) {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    chosenContextModels A i R ⟶ chosenContextModels A i S where
  app U := (coefficientChange (U.unop.val i).selected b).toCatHom
  naturality e := Cat.ext (Context.coefficientSquare (leOfHom e.unop i) b)

/-- The actual coefficient comparison for a fixed original representative in a
supported context. It is constructed from the native scalar square, with no
naturality or effectivity conclusion accepted as an input. -/
def chosenRepresentativeChi {i m : J} (f : i ⟶ m) (U : ChosenContextFamily A)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    modelPullback (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
      (U.property.1.representative f)) R ⋙ coefficientChange (U.val i).selected b ≅
    coefficientChange (U.val m).selected b ⋙
      modelPullback (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
        (U.property.1.representative f)) S :=
  eqToIso (model_coefficient_square _ b)

/-- The native coefficient comparison commutes simultaneously with context
restriction and the original chosen representative, as equality of natural
transformations on the entire admissible context category. -/
theorem chosenCoefficientChange_representative {i m : J} (f : i ⟶ m)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    chosenRepresentativeModels A f R ≫ chosenCoefficientChange A i b =
      chosenCoefficientChange A m b ≫ chosenRepresentativeModels A f S := by
  apply NatTrans.ext
  funext U
  exact Cat.ext (model_coefficient_square _ b)

/-- Restrict the originally indexed identification at its original endpoints.
Both representative supports and the original witness support belong to the context itself. -/
def chosenIdentification (U : ChosenContextFamily A) (a : A.Index) :
    ComparisonWitness
      (restrictedInterpretation (A.left a) (U.val (A.source a)) (U.val (A.target a))
        (U.property.2 a).1)
      (restrictedInterpretation (A.right a) (U.val (A.source a)) (U.val (A.target a))
        (U.property.2 a).2.1) :=
  restrictComparison (A.witness a) _ _ (U.property.2 a).1 (U.property.2 a).2.1
    (U.property.2 a).2.2

/-- On every retained total primitive the identification uses the restriction of
its specifically given original tree, with the same original identification index. -/
theorem chosenIdentification_total_tree (U : ChosenContextFamily A) (a : A.Index)
    (f : (U.val (A.source a)).selected.signature.Total) :
    ((chosenIdentification A U a).total f).val =
      ((A.witness a).total ((U.val (A.source a)).names.val.onTotal f)).val.restrict
        (U.val (A.target a)) ((U.property.2 a).2.2.total f) := rfl

/-- Quantity comparisons likewise preserve the actual original indexed tree;
no alternative derivability witness is selected. -/
theorem chosenIdentification_quantity_tree (U : ChosenContextFamily A) (a : A.Index)
    (q : (U.val (A.source a)).selected.signature.Quantity) :
    ((chosenIdentification A U a).quantity q).val =
      ((A.witness a).quantity ((U.val (A.source a)).names.val.onQuantity q)).val.restrict
        (U.val (A.target a)) ((U.property.2 a).2.2.quantity q) := rfl

/-- The restricted original identification equates the actual native pullbacks
on every model and linear map, by soundness of the retained original trees. -/
theorem chosenIdentification_models (U : ChosenContextFamily A) (a : A.Index)
    (R : CommAlgCat.{u} k) :
    modelPullback (restrictedInterpretation (A.left a) (U.val (A.source a))
      (U.val (A.target a)) (U.property.2 a).1) R =
    modelPullback (restrictedInterpretation (A.right a) (U.val (A.source a))
      (U.val (A.target a)) (U.property.2 a).2.1) R :=
  modelPullback_eq _ _ ⟨chosenIdentification A U a⟩ R

/-- Transport native model pullback along equality of its presentation endpoints.
This private API connects the existential restricted representative to its native action. -/
private theorem modelPullback_heq {P Q W Z : Presentation k}
    (i : Interpretation P Q) (l : Interpretation W Z) (p : P = W) (q : Q = Z)
    (e : HEq i l) (R : CommAlgCat.{u} k) :
    HEq (modelPullback i R) (modelPullback l R) := by
  subst W
  subst Z
  cases eq_of_heq e
  rfl

/-- Section 7.1's full context supplies the existing constructive restriction
of all original unit and composition trees, retaining the same arrow index category. -/
theorem chosenContext_native_restricted_exists (U : ChosenContextFamily A) :
    ∃ E : ChosenInterpretations k J,
      (∀ i, E.presentation i = (U.val i).selected) ∧
      (∀ {i m} (f : i ⟶ m), HEq (E.rep f)
        (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
          (U.property.1.representative f))) ∧
      (∀ i, ∀ a b, HEq a b →
        HEq ((E.unit i).total a).val (((D.unit i).total ((U.val i).names.val.onTotal b)).val.restrict
          (U.val i) ((U.property.1.unit i).total b))) ∧
      (∀ i, ∀ a b, HEq a b →
        HEq ((E.unit i).quantity a).val (((D.unit i).quantity ((U.val i).names.val.onQuantity b)).val.restrict
          (U.val i) ((U.property.1.unit i).quantity b))) ∧
      (∀ {i m n} (f : i ⟶ m) (g : m ⟶ n), ∀ a b, HEq a b →
        HEq ((E.composition f g).total a).val
          (((D.composition f g).total ((U.val i).names.val.onTotal b)).val.restrict
            (U.val n) ((U.property.1.composition f g).total b))) ∧
      (∀ {i m n} (f : i ⟶ m) (g : m ⟶ n), ∀ a b, HEq a b →
        HEq ((E.composition f g).quantity a).val
          (((D.composition f g).quantity ((U.val i).names.val.onQuantity b)).val.restrict
            (U.val n) ((U.property.1.composition f g).quantity b))) ∧
      (∀ {i m} (f : i ⟶ m) (R : CommAlgCat.{u} k),
        HEq (((E.theoryFunctor.op ⋙ nativeModels R).map f.op).toFunctor)
          (modelPullback (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
            (U.property.1.representative f)) R)) := by
  obtain ⟨E, objects, reps, unitsT, unitsQ, compsT, compsQ⟩ :=
    D.restricted_exists U.val U.property.1
  refine ⟨E, objects, reps, unitsT, unitsQ, compsT, compsQ, ?_⟩
  intro i m f R
  change HEq (modelPullback (E.rep f) R) _
  exact modelPullback_heq _ _ (objects i) (objects m) (reps f) R

end SHIGURE.SemanticChanges.TensorTheory
