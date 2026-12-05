import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedChosenContextData
import Formal.SHIGURE.Part3.SemanticChanges.TheoryRowsReindex

/-! # Chosen contexts for native tensor models with specified domains

All representatives retain their actual relation and partial names. The original
program trees of units, composites and indexed identifications restrict through
the existing total-program theorem. Native specified-domain rows supply every
model map, scalar extension and coherent comparison; they are not reconstructed.
-/

open CategoryTheory
open CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
universe u j h x
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.Specified

variable {k : Type u} [CommRing k] {J : Type j} [Category.{h} J]
  (D : ChosenContextInterpretations.{u,j,h,x} k J)

/-- Use the existing quotient action on actual specified diagrams and all compatible linear maps. -/
def nativeModels (R : CommAlgCat.{u} k) : (Presentation k)ᵒᵖ ⥤ Cat :=
  (tensorRows k).row R

/-- Each original object index selects an actual functor from the full admissible
context order to tensor presentations, using the native name inclusions. -/
def chosenContextTheory (i : J) : D.ContextFamily ⥤ Presentation k where
  obj U := (U.val i).selected
  map f := (Context.between (leOfHom f i)).arrow
  map_id U := Context.between_id (U.val i)
  map_comp f g := (Context.between_comp (leOfHom f _) (leOfHom g _)).symm

/-- Section 7.1 context restriction acts on native tensor models and every linear
model map, at each original object index and coefficient algebra. -/
def chosenContextModels (i : J) (R : CommAlgCat.{u} k) :
    (D.ContextFamily)ᵒᵖ ⥤ Cat :=
  (chosenContextTheory D i).op ⋙ nativeModels R

/-- The context functor's arrow is exactly the native restriction functor on all
models and arrows. Its relation, domain and partial-value data are therefore
the existing `Context.models_relation`, `models_domain` and `models_partialValue`. -/
theorem chosenContextModels_map (i : J) (R : CommAlgCat.{u} k)
    {U V : (D.ContextFamily)ᵒᵖ} (f : U ⟶ V) :
    ((chosenContextModels D i R).map f).toFunctor =
      Context.models (leOfHom f.unop i) R := rfl

/-- Equal quotient arrows have identical native pullbacks, by the existing global row action. -/
theorem pullback_of_arrow_eq {P Q : Presentation k} (i l : Interpretation P Q)
    (same : i.arrow = l.arrow) (R : CommAlgCat.{u} k) :
    pullback i R = pullback l R :=
  congrArg (fun f : P ⟶ Q => ((nativeModels R).map f.op).toFunctor) same

/-- The given representative induces a natural transformation between the native
model actions on all admissible contexts. Support comes from the original chosen family. -/
def chosenRepresentativeModels {i m : J} (f : i ⟶ m) (R : CommAlgCat.{u} k) :
    chosenContextModels D m R ⟶ chosenContextModels D i R where
  app U := (pullback (restrictRepresentative (D.rep f) (U.unop.val i)
    (U.unop.val m) (U.unop.property.representative f)) R).toCatHom
  naturality {U V} e := by
    apply Cat.ext
    let small := V.unop
    let large := U.unop
    let hi := leOfHom e.unop i
    let hm := leOfHom e.unop m
    let rsmall := restrictRepresentative (D.rep f) (small.val i) (small.val m)
      (small.property.representative f)
    let rlarge := restrictRepresentative (D.rep f) (large.val i) (large.val m)
      (large.property.representative f)
    change pullback (Context.between hm) R ⋙ pullback rsmall R =
      pullback rlarge R ⋙ pullback (Context.between hi) R
    calc
      _ = pullback ((Context.between hm).comp rsmall) R :=
        theory_composition rsmall (Context.between hm) R
      _ = pullback (rlarge.comp (Context.between hi)) R :=
        pullback_of_arrow_eq _ _
          (Context.representativeSquare (D.rep f) hi hm
            (small.property.representative f) (large.property.representative f)).symm R
      _ = _ := (theory_composition (Context.between hi) rlarge R).symm

/-- Actual scalar extension is natural on the full ordered context category;
the native coefficient square proves naturality on models and linear arrows. -/
def chosenCoefficientChange (i : J) {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    chosenContextModels D i R ⟶ chosenContextModels D i S where
  app U := (coefficientChange (U.unop.val i).selected b).toCatHom
  naturality {U V} e := by
    apply Cat.ext
    change Context.models (leOfHom e.unop i) R ⋙ coefficientChange (V.unop.val i).selected b =
      coefficientChange (U.unop.val i).selected b ⋙ Context.models (leOfHom e.unop i) S
    exact Context.coefficientSquare (leOfHom e.unop i) b

/-- The actual coefficient comparison for a fixed original representative in a
supported context. It is constructed from the native scalar square, with no
naturality or effectivity conclusion accepted as an input. -/
def chosenRepresentativeChi {i m : J} (f : i ⟶ m) (U : D.ContextFamily)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    pullback (restrictRepresentative (D.rep f) (U.val i) (U.val m)
      (U.property.representative f)) R ⋙ coefficientChange (U.val i).selected b ≅
    coefficientChange (U.val m).selected b ⋙
      pullback (restrictRepresentative (D.rep f) (U.val i) (U.val m)
        (U.property.representative f)) S :=
  eqToIso (coefficient_square _ b)

/-- The native coefficient comparison commutes simultaneously with context
restriction and the original chosen representative, as equality of natural
transformations on the entire admissible context category. -/
theorem chosenCoefficientChange_representative {i m : J} (f : i ⟶ m)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) :
    chosenRepresentativeModels D f R ≫ chosenCoefficientChange D i b =
      chosenCoefficientChange D m b ≫ chosenRepresentativeModels D f S := by
  apply NatTrans.ext
  funext U
  apply Cat.ext
  change pullback (restrictRepresentative (D.rep f) (U.unop.val i) (U.unop.val m)
      (U.unop.property.representative f)) R ⋙ coefficientChange (U.unop.val i).selected b =
    coefficientChange (U.unop.val m).selected b ⋙
      pullback (restrictRepresentative (D.rep f) (U.unop.val i) (U.unop.val m)
        (U.unop.property.representative f)) S
  exact coefficient_square _ b

/-- Restrict every original total-program unit/composition tree with the existing theorem. -/
theorem chosenTotalRestriction (U : D.ContextFamily) :
    ∃ E : TensorTheory.ChosenInterpretations k J,
      (∀ i, E.presentation i = (U.val i).total.selected) ∧
      (∀ {i m} (f : i ⟶ m), HEq (E.rep f)
        (TensorTheory.restrictedInterpretation (D.rep f).program (U.val i).total (U.val m).total
          (U.property.representative f).programs)) ∧
      (∀ i, ∀ a b, HEq a b →
        HEq ((E.unit i).total a).val
          (((D.unit i).program.total ((U.val i).total.names.val.onTotal b)).val.restrict
            (U.val i).total ((U.property.unit i).total b))) ∧
      (∀ i, ∀ a b, HEq a b →
        HEq ((E.unit i).quantity a).val
          (((D.unit i).program.quantity ((U.val i).total.names.val.onQuantity b)).val.restrict
            (U.val i).total ((U.property.unit i).quantity b))) ∧
      (∀ {i m n} (f : i ⟶ m) (g : m ⟶ n), ∀ a b, HEq a b →
        HEq ((E.composition f g).total a).val
          (((D.composition f g).program.total ((U.val i).total.names.val.onTotal b)).val.restrict
            (U.val n).total ((U.property.composition f g).total b))) ∧
      (∀ {i m n} (f : i ⟶ m) (g : m ⟶ n), ∀ a b, HEq a b →
        HEq ((E.composition f g).quantity a).val
          (((D.composition f g).program.quantity ((U.val i).total.names.val.onQuantity b)).val.restrict
            (U.val n).total ((U.property.composition f g).quantity b))) :=
  D.totalChosen.restricted_exists (fun i => (U.val i).total) U.property.total

/-- Equality of endpoints and actual programs transports their quotient arrows without expanding composition. -/
private theorem totalArrowHEq {P Q P' Q' : TensorTheory.Presentation k}
    (i : TensorTheory.Interpretation P Q) (l : TensorTheory.Interpretation P' Q')
    (p : P = P') (q : Q = Q') (same : HEq i l) : HEq i.arrow l.arrow := by
  subst P'
  subst Q'
  cases eq_of_heq same
  rfl

/-- The existing total-program functor's laws transfer abstractly to the exact specified restriction data. -/
private def restrictedTotalFunctor (U : D.ContextFamily) : J ⥤ TensorTheory.Presentation k where
  obj i := (U.val i).total.selected
  map f := (TensorTheory.restrictedInterpretation (D.rep f).program
    (U.val _).total (U.val _).total (U.property.representative f).programs).arrow
  map_id i := by
    let E := Classical.choose (chosenTotalRestriction D U)
    have spec := Classical.choose_spec (chosenTotalRestriction D U)
    let F := functorOfPointwiseHEq E.theoryFunctor (fun i => (U.val i).total.selected)
      (fun {_ _} f => (TensorTheory.restrictedInterpretation (D.rep f).program
        (U.val _).total (U.val _).total (U.property.representative f).programs).arrow)
      spec.1 (fun {_ _} f => totalArrowHEq _ _ (spec.1 _) (spec.1 _) (spec.2.1 f))
    exact F.map_id i
  map_comp f g := by
    let E := Classical.choose (chosenTotalRestriction D U)
    have spec := Classical.choose_spec (chosenTotalRestriction D U)
    let F := functorOfPointwiseHEq E.theoryFunctor (fun i => (U.val i).total.selected)
      (fun {_ _} f => (TensorTheory.restrictedInterpretation (D.rep f).program
        (U.val _).total (U.val _).total (U.property.representative f).programs).arrow)
      spec.1 (fun {_ _} f => totalArrowHEq _ _ (spec.1 _) (spec.1 _) (spec.2.1 f))
    exact F.map_comp f g

/-- The selected specified presentations form a theory functor using the same original trees and names. -/
def restrictedTheoryFunctor (U : D.ContextFamily) : J ⥤ Presentation k where
  obj i := (U.val i).selected
  map f := (restrictRepresentative (D.rep f) (U.val _) (U.val _)
    (U.property.representative f)).arrow
  map_id i := by
    have totalUnit := (restrictedTotalFunctor D U).map_id i
    refine Quotient.sound ⟨Quotient.exact totalUnit, ?_, ?_⟩
    · funext r
      apply Subtype.ext
      exact congrFun (D.unit i).relations r.val
    · funext p
      apply Subtype.ext
      exact congrFun (D.unit i).partials p.val
  map_comp f g := by
    have totalComp := (restrictedTotalFunctor D U).map_comp f g
    refine Quotient.sound ⟨Quotient.exact totalComp, ?_, ?_⟩
    · funext r
      apply Subtype.ext
      exact congrFun (D.composition f g).relations r.val
    · funext p
      apply Subtype.ext
      exact congrFun (D.composition f g).partials p.val

/-- The same original arrow index uses exactly the supported specified representative. -/
theorem restrictedTheoryFunctor_map (U : D.ContextFamily) {i m : J} (f : i ⟶ m) :
    (restrictedTheoryFunctor D U).map f =
      (restrictRepresentative (D.rep f) (U.val i) (U.val m) (U.property.representative f)).arrow := rfl

/-- Every selected relation name is the name of the original representative. -/
theorem restrictedRepresentative_relation (U : D.ContextFamily) {i m : J} (f : i ⟶ m)
    (r : (U.val i).relations) :
    (restrictRepresentative (D.rep f) (U.val i) (U.val m) (U.property.representative f)).relation r =
      ⟨(D.rep f).relation r.val, (U.property.representative f).relationNames r⟩ := rfl

/-- Every selected partial map retains its actual original domain/value name. -/
theorem restrictedRepresentative_partial (U : D.ContextFamily) {i m : J} (f : i ⟶ m)
    (p : (U.val i).partials) :
    (restrictRepresentative (D.rep f) (U.val i) (U.val m) (U.property.representative f)).partialOp p =
      ⟨(D.rep f).partialOp p.val, (U.property.representative f).partialNames p⟩ := rfl

/-- The selected representative keeps exactly the original required-Law tree on each retained Law. -/
theorem restrictedRepresentative_law_tree (U : D.ContextFamily) {i m : J} (f : i ⟶ m)
    (l : (U.val i).total.selected.LawName) :
    ((restrictRepresentative (D.rep f) (U.val i) (U.val m)
      (U.property.representative f)).program.lawProof l).val =
      ((D.rep f).program.lawProof ((U.val i).total.lawName l)).val.restrict
        (U.val m).total ((U.property.representative f).programs.laws l) := rfl

/-- An originally indexed identification restricts its original programs and both diagram-name equalities. -/
def chosenIdentification (U : D.ContextFamily) (a : D.identificationIndex) :
    Comparison
      (restrictRepresentative (D.identificationLeft a) (U.val (D.identificationSource a))
        (U.val (D.identificationTarget a)) (U.property.identificationLeft a))
      (restrictRepresentative (D.identificationRight a) (U.val (D.identificationSource a))
        (U.val (D.identificationTarget a)) (U.property.identificationRight a)) :=
  (D.identification a).restrict _ _ (U.property.identificationLeft a)
    (U.property.identificationRight a) (U.property.identification a)

/-- The selected identification's total tree is exactly the restriction of the original indexed tree. -/
theorem chosenIdentification_total_tree (U : D.ContextFamily) (a : D.identificationIndex)
    (f : (U.val (D.identificationSource a)).total.selected.signature.Total) :
    ((chosenIdentification D U a).program.total f).val =
      ((D.identification a).program.total
        ((U.val (D.identificationSource a)).total.names.val.onTotal f)).val.restrict
          (U.val (D.identificationTarget a)).total ((U.property.identification a).total f) := rfl

/-- The selected identification's quantity tree likewise retains the original chosen derivation. -/
theorem chosenIdentification_quantity_tree (U : D.ContextFamily) (a : D.identificationIndex)
    (q : (U.val (D.identificationSource a)).total.selected.signature.Quantity) :
    ((chosenIdentification D U a).program.quantity q).val =
      ((D.identification a).program.quantity
        ((U.val (D.identificationSource a)).total.names.val.onQuantity q)).val.restrict
          (U.val (D.identificationTarget a)).total ((U.property.identification a).quantity q) := rfl

/-- All native linear model maps respect the selected original identification and its diagram names. -/
theorem chosenIdentification_models (U : D.ContextFamily) (a : D.identificationIndex)
    (R : CommAlgCat.{u} k) :
    pullback (restrictRepresentative (D.identificationLeft a) (U.val (D.identificationSource a))
      (U.val (D.identificationTarget a)) (U.property.identificationLeft a)) R =
    pullback (restrictRepresentative (D.identificationRight a) (U.val (D.identificationSource a))
      (U.val (D.identificationTarget a)) (U.property.identificationRight a)) R := by
  let w := chosenIdentification D U a
  exact pullback_of_arrow_eq _ _
    (Quotient.sound ⟨⟨w.program⟩, w.relations, w.partials⟩) R

/-- The native model row at one full admissible context, with all original theory arrows. -/
def chosenModels (U : D.ContextFamily) (R : CommAlgCat.{u} k) : Jᵒᵖ ⥤ Cat :=
  (restrictedTheoryFunctor D U).op ⋙ nativeModels R

/-- Every original theory arrow in the model row is the native pullback on all models and linear maps. -/
theorem chosenModels_map (U : D.ContextFamily) (R : CommAlgCat.{u} k)
    {i m : J} (f : i ⟶ m) :
    ((chosenModels D U R).map f.op).toFunctor =
      pullback (restrictRepresentative (D.rep f) (U.val i) (U.val m)
        (U.property.representative f)) R := rfl

/-- The full coefficient-theory family at each admissible context is the existing global tensor family reindexed along its actual theory functor. -/
def chosenFullCoefficientFamily (U : D.ContextFamily) :
    CoefficientTheoryFamily (CommAlgCat.{u} k) J :=
  (tensorRows k).reindexFamily (restrictedTheoryFunctor D U).op tensorUnitNatural tensorCompNatural

/-- Fiber readout identifies the reindexed family with the native category of tensor models. -/
theorem chosenFullCoefficientFamily_fiber (U : D.ContextFamily)
    (R : CommAlgCat.{u} k) (i : J) :
    (chosenFullCoefficientFamily D U).fiber R i = Cat.of (Models (U.val i).selected R) := rfl

/-- Theory transport in the coherent family is the original restricted representative's native model pullback. -/
theorem chosenFullCoefficientFamily_theoryPullback (U : D.ContextFamily)
    (R : CommAlgCat.{u} k) {i m : J} (f : i ⟶ m) :
    (chosenFullCoefficientFamily D U).theoryPullback R f =
      pullback (restrictRepresentative (D.rep f) (U.val i) (U.val m)
        (U.property.representative f)) R := rfl

/-- Ring transport in the coherent family is actual scalar extension on the selected presentation. -/
theorem chosenFullCoefficientFamily_change (U : D.ContextFamily)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) (i : J) :
    (chosenFullCoefficientFamily D U).coefficientChange b i =
      coefficientChange (U.val i).selected b := rfl

/-- The coherent family's interchange is the actual native representative/scalar comparison already constructed above. -/
theorem chosenFullCoefficientFamily_interchange (U : D.ContextFamily)
    {R S : CommAlgCat.{u} k} (b : R ⟶ S) {i m : J} (f : i ⟶ m) :
    (chosenFullCoefficientFamily D U).interchange b f = chosenRepresentativeChi D f U b :=
  ((tensorRows k).reindex (restrictedTheoryFunctor D U).op).readInterchange
    ((tensorRows k).reindex_unitNatural (restrictedTheoryFunctor D U).op tensorUnitNatural)
    ((tensorRows k).reindex_compNatural (restrictedTheoryFunctor D U).op tensorCompNatural) b f

/-- The ring unit at a selected context is the original native scalar-unit natural isomorphism. -/
theorem chosenFullCoefficientFamily_coefficientUnit (U : D.ContextFamily)
    (R : CommAlgCat.{u} k) (i : J) :
    HEq ((chosenFullCoefficientFamily D U).coefficientUnit R i)
      (scalarUnit (U.val i).selected R) :=
  heq_of_eq (((tensorRows k).reindex (restrictedTheoryFunctor D U).op).readCoeffUnit
    ((tensorRows k).reindex_unitNatural (restrictedTheoryFunctor D U).op tensorUnitNatural)
    ((tensorRows k).reindex_compNatural (restrictedTheoryFunctor D U).op tensorCompNatural) R i)

/-- The ring compositor at a selected context is the original native scalar-tower natural isomorphism. -/
theorem chosenFullCoefficientFamily_coefficientComposition (U : D.ContextFamily)
    {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) (i : J) :
    HEq ((chosenFullCoefficientFamily D U).coefficientComposition b c i)
      (scalarTower (U.val i).selected b c) :=
  heq_of_eq (((tensorRows k).reindex (restrictedTheoryFunctor D U).op).readCoeffComp
    ((tensorRows k).reindex_unitNatural (restrictedTheoryFunctor D U).op tensorUnitNatural)
    ((tensorRows k).reindex_compNatural (restrictedTheoryFunctor D U).op tensorCompNatural) b c i)

/-- The actual context-inclusion arrow satisfies the global scalar-unit modification square.
This is the context/ring unit compatibility of the native family, discharged by global tensor coherence. -/
theorem chosenContext_scalarUnit {U V : D.ContextFamily} (inside : U ≤ V)
    (i : J) (R : CommAlgCat.{u} k) :
    (tensorRows k).UnitAt R (Context.between (inside i)).arrow.op :=
  tensorUnitNatural R _

/-- The actual context-inclusion arrow satisfies the global scalar-tower modification square.
It supplies context/ring composition compatibility for every pair of algebra maps. -/
theorem chosenContext_scalarComposition {U V : D.ContextFamily} (inside : U ≤ V)
    (i : J) {R S T : CommAlgCat.{u} k} (b : R ⟶ S) (c : S ⟶ T) :
    (tensorRows k).CompAt b c (Context.between (inside i)).arrow.op :=
  tensorCompNatural b c _

/-- Fixed-ring rows use the ordinary functor on all admissible contexts and the native original-index model row.
Their square is the previously proved actual representative/context naturality, with the row orientation. -/
def chosenContextRows (R : CommAlgCat.{u} k) : TheoryRows (D.ContextFamily)ᵒᵖ Jᵒᵖ where
  coeff i := (chosenContextModels D i.unop R).toPseudoFunctor'
  pull U {_X _Y} f := (chosenModels D U.unop R).map f
  pull_id U i := (chosenModels D U.unop R).map_id i
  pull_comp U {_X _Y _Z} f g := (chosenModels D U.unop R).map_comp f g
  square {_U _V} e {_X _Y} f := ((chosenRepresentativeModels D f.unop R).naturality e).symm

/-- Context units in the fixed-ring rows are equality transports of the existing ordinary context model functor. -/
theorem chosenContextRows_unitNatural (R : CommAlgCat.{u} k) (U : (D.ContextFamily)ᵒᵖ) :
    (chosenContextRows D R).UnitNatural U := by
  intro X Y f
  unfold TheoryRows.UnitAt
  simp only [chosenContextRows, Functor.toPseudoFunctor'_mapId, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- Context composition in the fixed-ring rows is equality transport of native successive restrictions. -/
theorem chosenContextRows_compNatural (R : CommAlgCat.{u} k)
    {U V W : (D.ContextFamily)ᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    (chosenContextRows D R).CompNatural f g := by
  intro X Y i
  unfold TheoryRows.CompAt
  simp only [chosenContextRows, Functor.toPseudoFunctor'_mapComp, eqToIso.hom,
    whiskerLeft_eqToHom, eqToHom_whiskerRight, eqToHom_trans]

/-- The fixed-ring coherent context/theory family reuses row assembly and its unit/composition modifications. -/
def chosenContextFamily (R : CommAlgCat.{u} k) : CoefficientTheoryFamily (D.ContextFamily)ᵒᵖ J :=
  (chosenContextRows D R).assemble (chosenContextRows_unitNatural D R) (chosenContextRows_compNatural D R)

/-- Actual context restriction is the context change of the assembled native family on every model and linear map. -/
theorem chosenContextFamily_change {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (i : J) :
    (chosenContextFamily D R).coefficientChange (homOfLE inside).op i = Context.models (inside i) R := rfl

/-- The native context change has the selected model rows as its explicit endpoints.
Its components and naturality cells are reused throughout the total-state readout. -/
def chosenContextChange {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) :
    (chosenModels D V R).toPseudoFunctor' ⟶ (chosenModels D U R).toPseudoFunctor' :=
  (chosenContextRows D R).change (homOfLE inside).op

/-- Every component of the strong context change is the whole native restriction
functor, retaining all tensor models and every linear model map. -/
theorem chosenContextChange_app {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (i : J) :
    ((chosenContextChange D inside R).app (.mk (Opposite.op i))).toFunctor =
      Context.models (inside i) R := rfl

/-- The context/theory interchange is the actual naturality cell of the same
native strong change used on every total state and state arrow. -/
def chosenContextInterchange {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) {i m : J} (f : i ⟶ m) :=
  Cat.Hom.toNatIso ((chosenContextChange D inside R).naturality f.op.toLoc)

/-- The interchange used in total state maps is exactly the assembled context/theory cell. -/
theorem chosenContextFamily_interchange {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) {i m : J} (f : i ⟶ m) :
    (chosenContextFamily D R).interchange (homOfLE inside).op f =
      chosenContextInterchange D inside R f := rfl

/-- The total-category map restricts actual native states and all noninvertible linear state arrows. -/
def chosenModelRestriction {U V : D.ContextFamily} (inside : U ≤ V) (R : CommAlgCat.{u} k) :
    TotalCategory (chosenModels D V R).toPseudoFunctor' ⥤
      TotalCategory (chosenModels D U R).toPseudoFunctor' :=
  Pseudofunctor.CoGrothendieck.map
    (F := (chosenModels D V R).toPseudoFunctor') (G := (chosenModels D U R).toPseudoFunctor')
    (chosenContextChange D inside R)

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
theorem chosenModelRestriction_obj {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (M : TotalCategory (chosenModels D V R).toPseudoFunctor') :
    (chosenModelRestriction D inside R).obj M =
      { base := M.base, fiber := (Context.models (inside M.base) R).obj M.fiber } :=
  chosenTotal_obj (chosenContextChange D inside R) M

/-- Context restriction retains the original theory index of every total state. -/
theorem chosenModelRestriction_base {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) (M : TotalCategory (chosenModels D V R).toPseudoFunctor') :
    ((chosenModelRestriction D inside R).obj M).base = M.base := rfl

/-- Every native state arrow is restricted, then composed with the constructed context/theory interchange.
The cell is `chosenContextInterchange`, and `chosenContextChange_app` identifies
the whole component functor with the native model restriction. -/
theorem chosenModelRestriction_state {U V : D.ContextFamily} (inside : U ≤ V)
    (R : CommAlgCat.{u} k) {M N : TotalCategory (chosenModels D V R).toPseudoFunctor'} (f : M ⟶ N) :
    HEq ((chosenModelRestriction D inside R).map f).fiber
      (@CategoryStruct.comp
        ((chosenModels D U R).toPseudoFunctor'.obj (.mk (Opposite.op M.base)))
        ((chosenModels D U R).toPseudoFunctor'.obj (.mk (Opposite.op M.base))).str.toCategoryStruct
        _ _ _
        (((chosenContextChange D inside R).app (.mk (Opposite.op M.base))).toFunctor.map f.fiber)
        ((Cat.Hom.toNatIso
          ((chosenContextChange D inside R).naturality f.base.op.toLoc)).hom.app N.fiber)) :=
  chosenTotal_state (chosenContextChange D inside R) f

end SHIGURE.SemanticChanges.TensorTheory.Specified
