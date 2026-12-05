import Formal.SHIGURE.Part3.SemanticChanges.TensorDeclarationContexts
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex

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

The two changing indices are presented by the ordinary functor on all admissible
contexts and the full ring-coefficient family at each context. The global tensor
unit and composition modifications, specialized to the actual context-inclusion
arrows, identify these with the same native scalar unit and tower cells. Thus
no product-index pseudofunctor is rebuilt. The fixed-ring context rows reuse
the existing row assembler and its strong changes to act on total categories.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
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
def nativeModels (R : CommAlgCat.{u} k) : (Presentation k)ᵒᵖ ⥤ Cat :=
  (tensorRows k).row R

/-- Each original object index selects an actual functor from the full admissible
context order to tensor presentations, using the native name inclusions. -/
def chosenContextTheory (i : J) : ChosenContextFamily A ⥤ Presentation k where
  obj U := (U.val i).selected
  map f := (Context.between (leOfHom f i)).arrow
  map_id U := Context.between_id (U.val i)
  map_comp f g := (Context.between_comp (leOfHom f _) (leOfHom g _)).symm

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
  naturality {U V} e := by
    apply Cat.ext
    change Context.models (leOfHom e.unop i) R ⋙ coefficientChange (V.unop.val i).selected b =
      coefficientChange (U.unop.val i).selected b ⋙ Context.models (leOfHom e.unop i) S
    exact Context.coefficientSquare (leOfHom e.unop i) b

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
  apply Cat.ext
  change modelPullback (restrictedInterpretation (D.rep f) (U.unop.val i) (U.unop.val m)
      (U.unop.property.1.representative f)) R ⋙ coefficientChange (U.unop.val i).selected b =
    coefficientChange (U.unop.val m).selected b ⋙
      modelPullback (restrictedInterpretation (D.rep f) (U.unop.val i) (U.unop.val m)
        (U.unop.property.1.representative f)) S
  exact model_coefficient_square _ b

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

/-- API helper for native representatives: transporting only the two endpoints preserves the actual quotient arrow. -/
private theorem interpretation_arrow_heq {P Q P' Q' : Presentation k}
    (i : Interpretation P Q) (l : Interpretation P' Q') (p : P = P') (q : Q = Q')
    (rep : HEq i l) : HEq i.arrow l.arrow := by
  subst P'
  subst Q'
  cases eq_of_heq rep
  rfl

/-- Section 7.1's actual selected representatives form a theory functor.
The existing restricted chosen family supplies all unit/composition laws; the abstract
pointwise transport keeps the specified selected objects and representative arrows definitionally. -/
def restrictedTheoryFunctor (U : ChosenContextFamily A) : J ⥤ Presentation k where
  obj i := (U.val i).selected
  map f := (restrictedInterpretation (D.rep f) (U.val _) (U.val _)
    (U.property.1.representative f)).arrow
  map_id i := by
    let E := Classical.choose (D.restricted_exists U.val U.property.1)
    have data := Classical.choose_spec (D.restricted_exists U.val U.property.1)
    exact (functorOfPointwiseHEq E.theoryFunctor (fun i => (U.val i).selected)
      (fun {i m} f => (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
        (U.property.1.representative f)).arrow) data.1
      (fun {i m} f => interpretation_arrow_heq (E.rep f) _
        (data.1 i) (data.1 m) (data.2.1 f))).map_id i
  map_comp f g := by
    let E := Classical.choose (D.restricted_exists U.val U.property.1)
    have data := Classical.choose_spec (D.restricted_exists U.val U.property.1)
    exact (functorOfPointwiseHEq E.theoryFunctor (fun i => (U.val i).selected)
      (fun {i m} f => (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
        (U.property.1.representative f)).arrow) data.1
      (fun {i m} f => interpretation_arrow_heq (E.rep f) _
        (data.1 i) (data.1 m) (data.2.1 f))).map_comp f g

/-- The restricted theory functor keeps the actual selected presentation as its object. -/
theorem restrictedTheoryFunctor_obj (U : ChosenContextFamily A) (i : J) :
    (restrictedTheoryFunctor A U).obj i = (U.val i).selected := rfl

/-- The restricted theory functor keeps the given restricted representative as its quotient arrow. -/
theorem restrictedTheoryFunctor_map (U : ChosenContextFamily A) {i m : J} (f : i ⟶ m) :
    (restrictedTheoryFunctor A U).map f =
      (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
        (U.property.1.representative f)).arrow := rfl

/-- The native model row at one full admissible context, with all original theory arrows. -/
def chosenModels (U : ChosenContextFamily A) (R : CommAlgCat.{u} k) : Jᵒᵖ ⥤ Cat :=
  (restrictedTheoryFunctor A U).op ⋙ nativeModels R

/-- Every original theory arrow in the model row is the native pullback on all models and linear maps. -/
theorem chosenModels_map (U : ChosenContextFamily A) (R : CommAlgCat.{u} k)
    {i m : J} (f : i ⟶ m) :
    ((chosenModels A U R).map f.op).toFunctor =
      modelPullback (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
        (U.property.1.representative f)) R := rfl

/-- The full coefficient-theory family at each admissible context is the existing global tensor family reindexed along its actual theory functor. -/
def chosenFullCoefficientFamily (U : ChosenContextFamily A) :
    CoefficientTheoryFamily (CommAlgCat.{u} k) J :=
  (tensorRows k).reindexFamily (restrictedTheoryFunctor A U).op tensorUnitNatural tensorCompNatural

/-- Fiber readout identifies the reindexed family with the native category of tensor models. -/
theorem chosenFullCoefficientFamily_fiber (U : ChosenContextFamily A)
    (R : CommAlgCat.{u} k) (i : J) :
    (chosenFullCoefficientFamily A U).fiber R i = Cat.of (Models (U.val i).selected R) := rfl

/-- Theory transport in the coherent family is the original restricted representative's native model pullback. -/
theorem chosenFullCoefficientFamily_theoryPullback (U : ChosenContextFamily A)
    (R : CommAlgCat.{u} k) {i m : J} (f : i ⟶ m) :
    (chosenFullCoefficientFamily A U).theoryPullback R f =
      modelPullback (restrictedInterpretation (D.rep f) (U.val i) (U.val m)
        (U.property.1.representative f)) R := rfl

/-- Ring transport in the coherent family is actual scalar extension on the selected presentation. -/
theorem chosenFullCoefficientFamily_change (U : ChosenContextFamily A)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (i : J) :
    (chosenFullCoefficientFamily A U).coefficientChange b i =
      coefficientChange (U.val i).selected b := rfl

/-- The coherent family's interchange is the actual native representative/scalar comparison already constructed above. -/
theorem chosenFullCoefficientFamily_interchange (U : ChosenContextFamily A)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {i m : J} (f : i ⟶ m) :
    (chosenFullCoefficientFamily A U).interchange b f = chosenRepresentativeChi A f U b :=
  ((tensorRows k).reindex (restrictedTheoryFunctor A U).op).readInterchange
    ((tensorRows k).reindex_unitNatural (restrictedTheoryFunctor A U).op tensorUnitNatural)
    ((tensorRows k).reindex_compNatural (restrictedTheoryFunctor A U).op tensorCompNatural) b f

/-- The ring unit at a selected context is the original native scalar-unit natural isomorphism. -/
theorem chosenFullCoefficientFamily_coefficientUnit (U : ChosenContextFamily A)
    (R : CommAlgCat.{u} k) (i : J) :
    HEq ((chosenFullCoefficientFamily A U).coefficientUnit R i)
      (modelScalarUnit (U.val i).selected R) :=
  heq_of_eq (((tensorRows k).reindex (restrictedTheoryFunctor A U).op).readCoeffUnit
    ((tensorRows k).reindex_unitNatural (restrictedTheoryFunctor A U).op tensorUnitNatural)
    ((tensorRows k).reindex_compNatural (restrictedTheoryFunctor A U).op tensorCompNatural) R i)

/-- The ring compositor at a selected context is the original native scalar-tower natural isomorphism. -/
theorem chosenFullCoefficientFamily_coefficientComposition (U : ChosenContextFamily A)
    {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) (i : J) :
    HEq ((chosenFullCoefficientFamily A U).coefficientComposition b c i)
      (modelScalarTower (U.val i).selected b c) :=
  heq_of_eq (((tensorRows k).reindex (restrictedTheoryFunctor A U).op).readCoeffComp
    ((tensorRows k).reindex_unitNatural (restrictedTheoryFunctor A U).op tensorUnitNatural)
    ((tensorRows k).reindex_compNatural (restrictedTheoryFunctor A U).op tensorCompNatural) b c i)

/-- The actual context-inclusion arrow satisfies the global scalar-unit modification square.
This is the context/ring unit compatibility of the native family, discharged by global tensor coherence. -/
theorem chosenContext_scalarUnit {U V : ChosenContextFamily A} (inside : U ≤ V)
    (i : J) (R : CommAlgCat.{u} k) :
    (tensorRows k).UnitAt R (Context.between (inside i)).arrow.op :=
  tensorUnitNatural R _

/-- The actual context-inclusion arrow satisfies the global scalar-tower modification square.
It supplies context/ring composition compatibility for every pair of algebra maps. -/
theorem chosenContext_scalarComposition {U V : ChosenContextFamily A} (inside : U ≤ V)
    (i : J) {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) :
    (tensorRows k).CompAt b c (Context.between (inside i)).arrow.op :=
  tensorCompNatural b c _

/-- Fixed-ring rows use the ordinary functor on all admissible contexts and the native original-index model row.
Their square is the previously proved actual representative/context naturality, with the row orientation. -/
def chosenContextRows (R : CommAlgCat.{u} k) : TheoryRows (ChosenContextFamily A)ᵒᵖ Jᵒᵖ where
  coeff i := (chosenContextModels A i.unop R).toPseudoFunctor'
  pull U {_X _Y} f := (chosenModels A U.unop R).map f
  pull_id U i := (chosenModels A U.unop R).map_id i
  pull_comp U {_X _Y _Z} f g := (chosenModels A U.unop R).map_comp f g
  square {_U _V} e {_X _Y} f := ((chosenRepresentativeModels A f.unop R).naturality e).symm

/-- Context units in the fixed-ring rows are equality transports of the existing ordinary context model functor. -/
theorem chosenContextRows_unitNatural (R : CommAlgCat.{u} k) (U : (ChosenContextFamily A)ᵒᵖ) :
    (chosenContextRows A R).UnitNatural U := by
  intro X Y f
  unfold TheoryRows.UnitAt
  simp only [chosenContextRows, Functor.toPseudoFunctor'_mapId, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Context composition in the fixed-ring rows is equality transport of native successive restrictions. -/
theorem chosenContextRows_compNatural (R : CommAlgCat.{u} k)
    {U V W : (ChosenContextFamily A)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    (chosenContextRows A R).CompNatural f g := by
  intro X Y i
  unfold TheoryRows.CompAt
  simp only [chosenContextRows, Functor.toPseudoFunctor'_mapComp, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- The fixed-ring coherent context/theory family reuses row assembly and its unit/composition modifications. -/
def chosenContextFamily (R : CommAlgCat.{u} k) : CoefficientTheoryFamily (ChosenContextFamily A)ᵒᵖ J :=
  (chosenContextRows A R).assemble (chosenContextRows_unitNatural A R) (chosenContextRows_compNatural A R)

/-- Actual context restriction is the context change of the assembled native family on every model and linear map. -/
theorem chosenContextFamily_change {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (i : J) :
    (chosenContextFamily A R).coefficientChange (homOfLE inside).op i = Context.models (inside i) R := rfl

/-- The native context change has the selected model rows as its explicit endpoints.
Its components and naturality cells are reused throughout the total-state readout. -/
def chosenContextChange {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) :
    (chosenModels A V R).toPseudoFunctor' ⟶ (chosenModels A U R).toPseudoFunctor' :=
  (chosenContextRows A R).change (homOfLE inside).op

/-- Every component of the strong context change is the whole native restriction
functor, retaining all tensor models and every linear model map. -/
theorem chosenContextChange_app {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (i : J) :
    ((chosenContextChange A inside R).app (.mk (Opposite.op i))).toFunctor =
      Context.models (inside i) R := rfl

/-- The context/theory interchange is the actual naturality cell of the same
native strong change used on every total state and state arrow. -/
def chosenContextInterchange {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) {i m : J} (f : i ⟶ m) :=
  Cat.Hom.toNatIso ((chosenContextChange A inside R).naturality f.op.toLoc)

/-- The interchange used in total state maps is exactly the assembled context/theory cell. -/
theorem chosenContextFamily_interchange {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) {i m : J} (f : i ⟶ m) :
    (chosenContextFamily A R).interchange (homOfLE inside).op f =
      chosenContextInterchange A inside R f := rfl

/-- The total-category map restricts actual native states and all noninvertible linear state arrows. -/
def chosenModelRestriction {U V : ChosenContextFamily A} (inside : U ≤ V) (R : CommAlgCat.{u} k) :
    TotalCategory (chosenModels A V R).toPseudoFunctor' ⥤
      TotalCategory (chosenModels A U R).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map
    (F := (chosenModels A V R).toPseudoFunctor') (G := (chosenModels A U R).toPseudoFunctor')
    (chosenContextChange A inside R)

/-- API helper for the native total action: the full mapped object retains its base and actual strong-transformation component. -/
private theorem chosenTotal_obj {F G : TheorySemantics.{j,h,u+1,u} J} (a : F ⟶ G)
    (M : TotalCategory F) :
    (Pseudofunctor.CoGrothendieck.map a).obj M =
      { base := M.base, fiber := (a.app (.mk (Opposite.op M.base))).toFunctor.obj M.fiber } := rfl

/-- API helper for the native total action: state maps use the original component map followed by the proved naturality cell. -/
private theorem chosenTotal_state {F G : TheorySemantics.{j,h,u+1,u} J} (a : F ⟶ G)
    {M N : TotalCategory F} (f : M ⟶ N) :
    HEq ((Pseudofunctor.CoGrothendieck.map a).map f).fiber
      (@CategoryStruct.comp (G.obj (.mk (Opposite.op M.base)))
        (G.obj (.mk (Opposite.op M.base))).str.toCategoryStruct _ _ _
        ((a.app (.mk (Opposite.op M.base))).toFunctor.map f.fiber)
        ((Cat.Hom.toNatIso (a.naturality f.base.op.toLoc)).hom.app N.fiber)) := HEq.rfl

/-- Context restriction keeps the original theory index and restricts the actual native tensor-model state. -/
theorem chosenModelRestriction_obj {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (M : TotalCategory (chosenModels A V R).toPseudoFunctor') :
    (chosenModelRestriction A inside R).obj M =
      { base := M.base, fiber := (Context.models (inside M.base) R).obj M.fiber } :=
  chosenTotal_obj (chosenContextChange A inside R) M

/-- Context restriction retains the original theory index of every total state. -/
theorem chosenModelRestriction_base {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (M : TotalCategory (chosenModels A V R).toPseudoFunctor') :
    ((chosenModelRestriction A inside R).obj M).base = M.base := rfl

/-- Every native state arrow is restricted, then composed with the constructed context/theory interchange.
The cell is `chosenContextInterchange`, and `chosenContextChange_app` identifies
the whole component functor with the native model restriction. -/
theorem chosenModelRestriction_state {U V : ChosenContextFamily A} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) {M N : TotalCategory (chosenModels A V R).toPseudoFunctor'} (f : M ⟶ N) :
    HEq ((chosenModelRestriction A inside R).map f).fiber
      (@CategoryStruct.comp
        ((chosenModels A U R).toPseudoFunctor'.obj (.mk (Opposite.op M.base)))
        ((chosenModels A U R).toPseudoFunctor'.obj (.mk (Opposite.op M.base))).str.toCategoryStruct
        _ _ _
        (((chosenContextChange A inside R).app (.mk (Opposite.op M.base))).toFunctor.map f.fiber)
        ((Cat.Hom.toNatIso
          ((chosenContextChange A inside R).naturality f.base.op.toLoc)).hom.app N.fiber)) :=
  chosenTotal_state (chosenContextChange A inside R) f

end SHIGURE.SemanticChanges.TensorTheory
