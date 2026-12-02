import Formal.SHIGURE.Part3.SemanticChanges.NativeCoefficientDirectRestrictionExamples
import Formal.SHIGURE.Part3.SemanticChanges.NativeCoherentTheoryMode
import Formal.SHIGURE.Part3.SemanticChanges.CanonicalPrimitiveIndexedRestriction

/-!
# Changing the coordinates of the standard Set coefficient functor

The two nullary constants in the native model of this example land in the first
sort. On the Bool model the second sort has an automorphism exchanging its two
elements while preserving both constants. We use that automorphism as a choice
of coordinates at one theory endpoint of the coefficient diagram represented
by the integer inclusion into the rationals.

The ordinary coefficient functor on Set models is the identity. Its reexpression
in the chosen coordinates is naturally isomorphic to the identity on every
model and intertwines every model map. A modification identifies the resulting
strong transformation with the standard identity transformation, including its
theory interchange. The direct six-equation variables and their semantic readout
then exhibit the nonidentity component of this coordinate comparison.
-/

open CategoryTheory CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace SHIGURE.SemanticChanges.NativeStandardCoefficientRestrictionExamples

open NativeCartesian CanonicalPrimitive PrimitiveIndexedDirectRestriction
open NativeCoefficientDirectRestrictionExamples (Models semantics ScalarStage ScalarArrow theoryArrow)

/-- The fixed vocabulary taken from the empty shared native signature. -/
private abbrev emptySignature := NativeCoefficientDirectRestrictionExamples.shared.signature

/-- Read the actual inclusion of the empty vocabulary into the two-sort signature. -/
private abbrev emptyNames := NativeCoefficientDirectRestrictionExamples.shared.left

/-- The Law presentation of the two named constants at each theory stage. -/
abbrev presentation := ComparisonContext.fixedPresentation Examples.signature

/-- The selected native representative fixes both constants and both sorts. -/
private abbrev literal := Interpretation.identity presentation.theory

/-- There are no argument positions in either nullary replacement. Thus literal
substitution of the identity term into itself gives the same nullary application. -/
private theorem literal_composed (n : Bool) :
    literal.translation.operation (.total n) = (literal.comp literal).translation.operation (.total n) := by
  apply congrArg (@Term.app Examples.signature [] (.total n))
  funext s v
  exact nomatch v

/-- The primitive computations give the representative-identification derivations
for all composable arrows of the two-stage theory diagram. -/
private def compWitness : InterpretationWitness (P := presentation) (Q := presentation)
    literal (literal.comp literal) where
  sortEq := rfl
  operation op := by
    cases op with
    | total n =>
      change DerivationPair presentation (literal.translation.operation (.total n)).graph
        ((literal.comp literal).translation.operation (.total n)).graph
      rw [literal_composed n]
      exact ⟨.refl _, .refl _⟩
    | partialOp n => exact nomatch n
    | quantity n => exact nomatch n
  relation n := nomatch n
  domain n := nomatch n

/-- All source declarations retained by the empty shared signature embed. -/
private theorem empty_inclusion : emptyNames.IsInclusion := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro x <;> exact nomatch x

/-- The actual identity interpretations of the two copies of the presentation,
with their unit and composition derivations and empty common vocabulary. -/
def presentations : TheoryPresentationData (Fin 2) where
  presentation _ := presentation
  representative _ := literal
  fixedSignature := emptySignature
  fixedNames _ := ⟨emptyNames, empty_inclusion⟩
  fixedSorts _ n := nomatch n
  identityWitness _ := {
    sortEq := rfl
    operation := fun _ => ⟨.refl _, .refl _⟩
    relation := fun n => nomatch n
    domain := fun n => nomatch n }
  compositionWitness _ _ := compWitness

/-- Empty shared names have no additional derivation obligations. -/
private def permitted : presentations.DerivedFixedRepresentatives := fun _ =>
  { sorts := fun n => nomatch n
    operation := fun op => by cases op <;> rename_i n <;> exact nomatch n
    relation := fun n => nomatch n
    domain := fun n => nomatch n }

/-- The common reference is the actual named reduct of the original Bool model. -/
private def reference : (rule (signatureTheory emptySignature)).Category :=
  (signatureRealization Examples.theory emptyNames).reduct.obj (Examples.model false)

/-- A map between empty reducts is the unique family indexed by the empty set. -/
private def emptyMap (X Y : (rule (signatureTheory emptySignature)).Category) : X ⟶ Y :=
  ⟨(fun s => nomatch s), {
    total := fun n => nomatch n
    relation := fun n => nomatch n
    partialOp := fun n => nomatch n
    quantity := fun n => nomatch n }⟩

/-- Two arbitrary maps of the common empty signature coincide on every sort. -/
private theorem empty_ext {X Y : (rule (signatureTheory emptySignature)).Category} (f g : X ⟶ Y) :
    f = g := Subtype.ext (funext fun s => nomatch s)

/-- Any empty native reduct identifies uniquely with the chosen reference. -/
private def emptyIso (X Y : (rule (signatureTheory emptySignature)).Category) : X ≅ Y where
  hom := emptyMap X Y
  inv := emptyMap Y X
  hom_inv_id := empty_ext _ _
  inv_hom_id := empty_ext _ _

/-- The native rule used by the independent primitive presentation. -/
private abbrev presentedRule := rule presentation.theory

/-- The actual empty reduct of each model of the primitive presentation. -/
private abbrev reduct := (signatureRealization presentation.theory emptyNames).reduct

/-- Attach the unique empty reference and keep all original primitive interpretations.
Both presentations have an empty required-Law family. -/
private def displayFunctor : Models ⥤ ReferencedPrimitiveModel reduct reference where
  obj A := ⟨⟨(show Model Examples.theory from A).obj, fun n => nomatch n.val⟩, emptyIso _ _⟩
  map f := ⟨⟨f.val, {
    total := f.property.total
    relation n := nomatch n
    partialOp n := nomatch n
    quantity n := nomatch n }⟩, empty_ext _ _⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Forget the reference and view the same structure as a native model. -/
private def forgetFunctor : ReferencedPrimitiveModel reduct reference ⥤ Models where
  obj A := ⟨(show Model presentation.theory from A.endpoint).obj, fun n => nomatch n⟩
  map f := ⟨f.val.val, {
    total := f.val.property.total
    relation n := nomatch n
    partialOp n := nomatch n
    quantity n := nomatch n }⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every isomorphism between these endpoints respects their empty references. -/
private def referenceIso {A B : ReferencedPrimitiveModel reduct reference}
    (e : A.endpoint ≅ B.endpoint) : A ≅ B where
  hom := ⟨e.hom, empty_ext _ _⟩
  inv := ⟨e.inv, empty_ext _ _⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

/-- Every native model and every native map occur in the referenced display. -/
private def display : Models ≌ ReferencedPrimitiveModel reduct reference where
  functor := displayFunctor
  inverse := forgetFunctor
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)
  counitIso := NatIso.ofComponents (fun _ => referenceIso (Iso.refl _)) (fun _ => rfl)
  functor_unitIso_comp _ := rfl

/-- Transporting an actual native model along equality transports each of its carriers. -/
private theorem transport_component {A B : presentedRule.Category} (e : A = B) (s : Bool) :
    (eqToHom e).val s = eqToHom (congrArg (fun M => presentedRule.carrier M s) e) := by
  cases e
  rfl

/-- The strict identity interpretation on models gives an identity-component
model isomorphism into its native pullback. These transparent components keep
the independent carrier calculation identical on every actual model. -/
private def identityToPull (B : presentedRule.Category) : B ≅ (pullback literal).obj B := by
  let e : (pullback literal).obj B = B :=
    congrArg (fun F : Model presentation.theory ⥤ Model presentation.theory => F.obj B)
      (Interpretation.pullback_identity presentation.theory)
  let f := (eqToHom e.symm : B ⟶ (pullback literal).obj B)
  let g := (eqToHom e : (pullback literal).obj B ⟶ B)
  have hf : f.val = (fun s => 𝟙 (presentedRule.carrier B s)) := funext (transport_component e.symm)
  have hg : g.val = (fun s => 𝟙 (presentedRule.carrier B s)) := funext (transport_component e)
  exact {
    hom := ⟨_, hf ▸ f.property⟩
    inv := ⟨_, hg ▸ g.property⟩
    hom_inv_id := Subtype.ext rfl
    inv_hom_id := Subtype.ext rfl }

/-- The effective native display compares the identity theory functor with
the interpreting pullback, by the computed model isomorphism on each target. -/
private def restrict {i k : Fin 2} (f : i ⟶ k) :
    theoryRestriction semantics f ⋙ display.functor ≅
      display.functor ⋙ nativeReferencePull presentations reference permitted f :=
  NatIso.ofComponents (fun A => referenceIso (identityToPull (display.functor.obj A).endpoint))
    (fun _ => rfl)

/-- The coherent indexed primitive mode for the entire native model diagram,
using the actual five programs, canonical reference and computed fiber equivalence. -/
def realized := theoryAction presentations reference permitted semantics (fun _ => display)
  (fun f => restrict f)

/-- Both sorts of this native model are Bool. All named constants take values
in the first sort, leaving the permutation of the second sort available. -/
private abbrev boolModel : Models := Examples.model false

/-- Fix the first carrier and toggle the variable second carrier. -/
private def flip : boolModel ⟶ boolModel :=
  ⟨fun s => if (show Bool from s) = true then ↾Bool.not else 𝟙 _, {
    total _ := rfl
    partialOp n := nomatch n
    quantity n := nomatch n
    relation n := nomatch n }⟩

/-- The chosen transition of coordinates on the distinguished native model. -/
private def flipIso : boolModel ≅ boolModel where
  hom := flip
  inv := flip
  hom_inv_id := Subtype.ext (funext fun s => ConcreteCategory.hom_ext (C := Type) _ _ (fun x => by
    cases s <;> cases x <;> rfl))
  inv_hom_id := Subtype.ext (funext fun s => ConcreteCategory.hom_ext (C := Type) _ _ (fun x => by
    cases s <;> cases x <;> rfl))

/-- At the second stage reexpress the distinguished model in its other coordinates.
The decision on model equality selects a representative for this example. -/
private def secondCoordinates (A : Models) : A ≅ A := by
  classical
  exact if h : A = boolModel then eqToIso h ≪≫ flipIso ≪≫ (eqToIso h).symm else Iso.refl A

/-- Both endpoint coordinate systems are isomorphisms of the actual models. -/
private def coordinates (i : Fin 2) (A : Models) : A ≅ A :=
  if i = 0 then Iso.refl A else secondCoordinates A

/-- Conjugating every map by its two endpoint coordinates presents the usual
identity coefficient functor on all native models and all native morphisms. -/
private def reexpress (i : Fin 2) : Models ⥤ Models :=
  (𝟭 Models).copyObj id (coordinates i)

/-- The natural isomorphism to these coordinates is defined on every native model. -/
private def displayCoordinates (i : Fin 2) : 𝟭 Models ≅ reexpress i :=
  (𝟭 Models).isoCopyObj id (coordinates i)

/-- The identity coefficient functor, displayed in the two choices of model coordinates.
Its theory interchange is the transition from one coordinate system to the other. -/
def change : semantics ⟶ semantics where
  app i := (reexpress i.as.unop).toCatHom
  naturality {i j} _ := Cat.Hom.isoMk ((displayCoordinates j.as.unop).symm ≪≫ displayCoordinates i.as.unop)
  naturality_naturality θ := by
    obtain rfl := LocallyDiscrete.eq_of_hom θ
    have e : θ = 𝟙 _ := Subsingleton.elim _ _
    subst θ
    simp
  naturality_id i := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    change ((displayCoordinates i.as.unop).inv.app A ≫ (displayCoordinates i.as.unop).hom.app A) ≫ 𝟙 _ =
      (reexpress i.as.unop).map (𝟙 A) ≫ 𝟙 _ ≫ 𝟙 _
    simp
  naturality_comp {i j k} f g := by
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    change ((displayCoordinates k.as.unop).inv.app A ≫ (displayCoordinates i.as.unop).hom.app A) ≫ 𝟙 _ =
      (reexpress k.as.unop).map (𝟙 A) ≫ 𝟙 _ ≫
        ((displayCoordinates k.as.unop).inv.app A ≫ (displayCoordinates j.as.unop).hom.app A) ≫
        𝟙 _ ≫ ((displayCoordinates j.as.unop).inv.app A ≫ (displayCoordinates i.as.unop).hom.app A) ≫ 𝟙 _
    simp [Category.assoc]

/-- The standard identity coefficient transformation and its coordinate presentation
are isomorphic by a modification, including compatibility at every theory arrow. -/
def standardComparison : 𝟙 semantics ≅ change :=
  Pseudofunctor.StrongTrans.isoMk (fun i => Cat.Hom.isoMk (displayCoordinates i.as.unop)) (by
    intro i j f
    apply Cat.Hom₂.ext
    apply NatTrans.ext
    funext A
    change (displayCoordinates j.as.unop).hom.app A ≫
        (displayCoordinates j.as.unop).inv.app A ≫ (displayCoordinates i.as.unop).hom.app A =
      (𝟙 _ ≫ 𝟙 _) ≫ (displayCoordinates i.as.unop).hom.app A
    simp)

/-- The coordinate convention for every arrow of the represented ring diagram. -/
private def stageAction : ScalarArrow i k → (semantics ⟶ semantics)
  | .refl _ => 𝟙 _
  | .inclusion => change

/-- Composition with either coefficient identity uses the corresponding unitor. -/
private def stageComp : (f : ScalarArrow i j) → (g : ScalarArrow j k) →
    stageAction ((show i ⟶ j from f) ≫ (show j ⟶ k from g)) ≅ stageAction f ≫ stageAction g
  | .refl _, g => (λ_ (stageAction g)).symm
  | .inclusion, .refl _ => (ρ_ change).symm

/-- The composable ring-stage arrows act with the canonical unit coherences.
The generator is the coordinate presentation of the standard identity functor. -/
def scalarFamily : CoefficientTheoryFamily ScalarStage (Fin 2) :=
  LocallyDiscrete.mkPseudofunctor (fun _ => semantics) (fun f => stageAction f)
    (fun _ => Iso.refl _) (fun f g => stageComp f g)
    (by
      intro i j k l f g h
      cases f <;> cases g <;> cases h <;>
        apply Pseudofunctor.StrongTrans.homCategory.ext <;> intro T <;>
        apply Cat.Hom₂.ext <;> apply NatTrans.ext <;> funext A <;>
        first | rfl | change 𝟙 _ ≫ (reexpress T.as.unop).map (𝟙 A) ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _; simp)
    (by intro i j f; cases f <;> dsimp [stageComp, stageAction] <;> bicategory)
    (by intro i j f; cases f <;> dsimp [stageComp, stageAction] <;> bicategory)

/-- On independent carrier functions the actual coefficient action precomposes and
postcomposes with the two native model coordinates. This computes the model
functor's carrier components on every preserving map. -/
def coefficientAction : Coefficient (CanonicalPrimitiveIndexedRestriction.chart realized)
    (CanonicalPrimitiveIndexedRestriction.chart realized)
    (scalarFamily.map (show ScalarStage.integer ⟶ ScalarStage.rational from ScalarArrow.inclusion).toLoc) where
  names _ := Equiv.refl _
  onHom {i} A B s f := (coordinates i A).inv.val s ≫ f ≫ (coordinates i B).hom.val s
  map_carrier _ _ := rfl

/-- The genuine changed six-equation variable across the generating theory arrow
has exactly the original value in the target model's specified coordinates. -/
theorem six_variable (A B : Models) (H : realized.Symbols theoryArrow A B)
    (s : (presentations.sharedNames 0 1).VariableSort) (x : (rule Examples.theory).carrier A s.val) :
    (CanonicalPrimitiveIndexedRestriction.coefficientSymbols realized realized coefficientAction
      theoryArrow A B H).val s x = (coordinates 1 B).hom.val s.val (H.val s x) := by
  let K := CanonicalPrimitiveIndexedRestriction.toImage realized theoryArrow A B H
  change (coordinates 1 B).hom.val s.val (K.val s.val x) = _
  rw [show K.val s.val = H.val s from
    CanonicalPrimitiveIndexedRestriction.toImage_variable realized theoryArrow A B H s]

/-- In the distinguished model the coordinate on the second sort sends false to true. -/
private theorem coordinate_point : (coordinates 1 boolModel).hom.val true false = true := by
  rw [coordinates, if_neg (by decide : (1 : Fin 2) ≠ 0), secondCoordinates, dif_pos rfl]
  rfl

/-- Starting with the identity state arrow, the directly changed native six-equation
symbol on the variable second sort sends false to true. -/
theorem six_symbol_changes_point :
    let s : (presentations.sharedNames 0 1).VariableSort := ⟨true, fun ⟨n, _⟩ => nomatch n⟩
    let D := CanonicalPrimitiveIndexedRestriction.chart realized
    let H := CanonicalPrimitiveIndexedRestriction.fromImage realized theoryArrow boolModel boolModel
      ⟨values D theoryArrow (𝟙 boolModel), 𝟙 boolModel, rfl⟩
    (CanonicalPrimitiveIndexedRestriction.coefficientSymbols realized realized coefficientAction
      theoryArrow boolModel boolModel H).val s false = true := by
  dsimp only
  rw [six_variable]
  exact coordinate_point

/-- Standard Set coefficient change in the chosen coordinates intertwines semantic
readout on the full native six-equation groupoid and all of its comparisons. -/
def sixReadout := CanonicalPrimitiveIndexedRestriction.coefficientReadout realized realized coefficientAction

end SHIGURE.SemanticChanges.NativeStandardCoefficientRestrictionExamples
