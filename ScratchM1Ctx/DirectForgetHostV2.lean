import ScratchM1Ctx.ReadoutsHost
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Cached direct forget object factory: first three obligations only

The original full independent target category and old raw forget functor are
retained. Only the new private functor has a direct base/fiber.val object field.
Explicit transported map readback and restoration to the original native map
are obligations four/five and are not asserted in this candidate.
-/

universe u j h x
noncomputable section
namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

/-- The canonical object selector reads every independent retained native
object directly, preserving its index and whole native model. -/
def contextForgetObjectV1
    (Z : Total ident U names (@kept) (@trees) R data) :
    TotalCategory (chosenModels ident U R).toPseudoFunctor' :=
  { base := Z.base, fiber := Z.fiber.val }

/-- Obligation one: the original raw forgetting object is exactly its direct
base/fiber.val selector on every independent retained object. -/
theorem contextForgetObject_readoutV1
    (Z : Total ident U names (@kept) (@trees) R data) :
    (forgetTotal ident U names (@kept) (@trees) R data).obj Z =
      contextForgetObjectV1 ident U names (@kept) (@trees) R data Z := by
  rfl

/-- The private direct-object forgetting functor reuses every original raw
forgetting map, transported only along the generated object equality. -/
def contextForgetTotalV1 :=
  (forgetTotal ident U names (@kept) (@trees) R data).copyObj
    (contextForgetObjectV1 ident U names (@kept) (@trees) R data)
    (fun Z => eqToIso
      (contextForgetObject_readoutV1 ident U names (@kept) (@trees) R data Z))

/-- Obligation two: the old raw forget functor and the direct-object functor
are whole naturally isomorphic by the installed copyObj constructor. -/
def contextForgetTotal_isoV1 :
    forgetTotal ident U names (@kept) (@trees) R data ≅
      contextForgetTotalV1 ident U names (@kept) (@trees) R data :=
  (forgetTotal ident U names (@kept) (@trees) R data).isoCopyObj
    (contextForgetObjectV1 ident U names (@kept) (@trees) R data)
    (fun Z => eqToIso
      (contextForgetObject_readoutV1 ident U names (@kept) (@trees) R data Z))

/-- Obligation three: direct forgetting of the shared restricted object
reads the same original whole native object, by its constructor eta equality. -/
theorem contextForgetRestrictedObjectV1
    (X : FixedTotal A.theoryFunctor names
      (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data) :
    (contextForgetTotalV1 ident U names (@kept) (@trees) R data).obj
        (restrictedObject ident U names (@kept) (@trees) R data X) =
      (nativeTotalRestriction ident U R).obj X.val := by
  rfl

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained

/-! The preceding V1 prefix is preserved exactly. The following V2 suffix
adds candidate obligations four/five only; their kernel acceptance is pending. -/
namespace SHIGURE.SemanticChanges.TensorTheory.FixedRetained
open CategoryTheory Opposite TensorRealization
open scoped CategoryTheory.Pseudofunctor.StrongTrans

variable {k : Type u} [CommRing k] {K : Signature.{u}} {J : Type j} [Category.{h} J]
  {A : ChosenInterpretations k J} (ident : ChosenIdentifications.{u,j,h,x} A)
  (U : ChosenContextFamily ident)
  (names : ∀ i, Subsignature K (A.presentation i).signature)
  (kept : ∀ {i l : J} (f : i ⟶ l), ComparisonWitness
    ((A.rep f).comp (sharedNameInterpretation (names i) (names i)))
    (sharedNameInterpretation (names i) (names l)))
  (trees : ∀ {i l : J} (f : i ⟶ l), ComparisonSupported (kept f)
    (RetainedPointwise.rawSharedContext (K := sharedPrimitiveTheory (names i)) (B := A.presentation i)
      (names i) (names i) (U.val i)) (U.val l))
  (R : CommAlgCat.{u} k) (data : TensorStructure R K)

universe uTR vTR

/-- Generic pre/post transport of an existing homogeneous whole-arrow Eq;
all category, endpoint, isomorphism, and arrow inputs are free variables. -/
private theorem directForget_transportEqV2
    {D : Type uTR} [Category.{vTR} D] {a b a' b' : D}
    (ea : a ≅ a') (eb : b ≅ b') {left right : a ⟶ b} (same : left = right) :
    ea.inv ≫ left ≫ eb.hom = ea.inv ≫ right ≫ eb.hom :=
  congrArg (fun arrow => ea.inv ≫ arrow ≫ eb.hom) same

/-- Generic identity conjugation, before any native object or model is instantiated. -/
private theorem directForget_identityConjugationV2
    {D : Type uTR} [Category.{vTR} D] {a b : D} (arrow : a ⟶ b) :
    𝟙 a ≫ arrow ≫ 𝟙 b = arrow :=
  (CategoryTheory.Category.id_comp (arrow ≫ 𝟙 b)).trans
    (CategoryTheory.Category.comp_id arrow)

/-- Obligation four: every original whole-map Eq is consumed internally
and read back after the explicit object transports of the direct forget functor. -/
theorem contextForgetTotal_transported_native_mapV2
    {X Y : FixedTotal A.theoryFunctor names
      (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data} (H : X ⟶ Y) :
    (contextForgetTotalV1 ident U names (@kept) (@trees) R data).map
        ((contextRestriction ident U names (@kept) (@trees) R data).map H) =
      (eqToIso (contextForgetObject_readoutV1 ident U names (@kept) (@trees) R data
      ((contextRestriction ident U names (@kept) (@trees) R data).obj X))).inv ≫
        (nativeTotalRestriction ident U R).map H.val ≫
      (eqToIso (contextForgetObject_readoutV1 ident U names (@kept) (@trees) R data
      ((contextRestriction ident U names (@kept) (@trees) R data).obj Y))).hom :=
  directForget_transportEqV2
    (eqToIso (contextForgetObject_readoutV1 ident U names (@kept) (@trees) R data
      ((contextRestriction ident U names (@kept) (@trees) R data).obj X)))
    (eqToIso (contextForgetObject_readoutV1 ident U names (@kept) (@trees) R data
      ((contextRestriction ident U names (@kept) (@trees) R data).obj Y)))
    (contextRestriction_map ident U names (@kept) (@trees) R data H)

/-- On every independent retained target arrow, the direct-object functor
retains the original raw forget map; only its identity transports are removed. -/
theorem contextForgetTotal_raw_mapV2
    {X Y : Total ident U names (@kept) (@trees) R data} (H : X ⟶ Y) :
    (contextForgetTotalV1 ident U names (@kept) (@trees) R data).map H =
      (forgetTotal ident U names (@kept) (@trees) R data).map H :=
  directForget_identityConjugationV2 ((forgetTotal ident U names (@kept) (@trees) R data).map H)

/-- Obligation five: every original fixed total H has the same raw native
map after direct forgetting, with its original source and target retained. -/
theorem contextForgetTotal_native_mapV2
    {X Y : FixedTotal A.theoryFunctor names
      (@ChosenInterpretations.rep k ‹CommRing k› J ‹Category.{h} J› A)
      (@original_rep_eq k ‹CommRing k› J ‹Category.{h} J› A) (@kept) R data} (H : X ⟶ Y) :
    (contextForgetTotalV1 ident U names (@kept) (@trees) R data).map
        ((contextRestriction ident U names (@kept) (@trees) R data).map H) =
      (nativeTotalRestriction ident U R).map H.val :=
  (contextForgetTotal_raw_mapV2 ident U names (@kept) (@trees) R data
    ((contextRestriction ident U names (@kept) (@trees) R data).map H)).trans
      (contextRestriction_map ident U names (@kept) (@trees) R data H)

end SHIGURE.SemanticChanges.TensorTheory.FixedRetained
