import Formal.SHIGURE.Part3.SemanticChanges.ChangeCategory
import Formal.SHIGURE.Part1.FixedModels
import Formal.SHIGURE.Part1.ContextSelectedProofs
import Mathlib.CategoryTheory.InducedCategory

/-!
# Primitive comparison presentations

Construction 7.5 shares fixed declarations, rather than duplicating them.
Its two endpoints are independently admitted models, and its extra symbols
are arbitrary allowable carrier maps satisfying the primitive diagrams.

## Implementation notes

The declaration amalgam is a quotient of the tagged declarations. This
identifies the shared signature once, including its operations, relations,
domains and quantities. Mixed interpretations are recorded as primitive
carrier families; the semantic arrow is subsequently reconstructed. The
induced category uses the ordinary comma-category square, so all comparison
maps and their composition are retained without choosing derivation trees
as additional object data.
-/

open CategoryTheory

universe u v w t h d z vd u' v' w' t' h' d' z' vd'

namespace SHIGURE.SemanticChanges

/-- The common fixed subsignature in Construction 7.5, including the declared
input/output sorts of its fixed operations. -/
structure SharedSignature (S T : Signature.{u}) where
  /-- The fixed sort and primitive declarations. -/
  signature : Signature.{u}
  /-- Their names at the independent source endpoint. -/
  left : SignatureNames signature S
  /-- Their names at the independent target endpoint. -/
  right : SignatureNames signature T

/-- The common declarations of Construction 7.5 form actual closed
subsignatures; unrelated names within one endpoint cannot be identified. -/
def SharedSignature.IsSubsignature {S T : Signature.{u}} (fixed : SharedSignature S T) : Prop :=
  fixed.left.IsInclusion ∧ fixed.right.IsInclusion

/-- Identify the two copies of each declared fixed name. -/
def DeclarationAmalgam {F A B : Type u} (left : F → A) (right : F → B) :=
  Quot (fun x y : A ⊕ B => ∃ f : F, x = Sum.inl (left f) ∧ y = Sum.inr (right f))

/-- The left endpoint's name in the amalgam. -/
def DeclarationAmalgam.left {F A B : Type u} (left : F → A) (right : F → B) (a : A) :
    DeclarationAmalgam left right := Quot.mk _ (.inl a)

/-- The right endpoint's name in the amalgam. -/
def DeclarationAmalgam.right {F A B : Type u} (left : F → A) (right : F → B) (b : B) :
    DeclarationAmalgam left right := Quot.mk _ (.inr b)

/-- Shared names are a single declaration, not two constrained copies. -/
theorem DeclarationAmalgam.shared {F A B : Type u} (left : F → A) (right : F → B) (f : F) :
    DeclarationAmalgam.left left right (left f) = DeclarationAmalgam.right left right (right f) :=
  Quot.sound ⟨f, rfl, rfl⟩

/-- Define a map on the declaration amalgam by giving its values at both
endpoints and checking their agreement on the common declarations. -/
def DeclarationAmalgam.desc {F A B : Type u} {left : F → A} {right : F → B}
    {X : Sort v} (l : A → X) (r : B → X) (agree : ∀ f, l (left f) = r (right f)) :
    DeclarationAmalgam left right → X :=
  Quot.lift (Sum.elim l r) (by
    rintro _ _ ⟨f, rfl, rfl⟩
    exact agree f)

/-- Glue typed primitive values over the amalgamated names. At a shared
declaration the endpoint values must agree after identifying their types. -/
def DeclarationAmalgam.descDependent {F A B : Type u} {left : F → A} {right : F → B}
    {X : DeclarationAmalgam left right → Sort v}
    (l : ∀ a, X (DeclarationAmalgam.left left right a))
    (r : ∀ b, X (DeclarationAmalgam.right left right b))
    (agree : ∀ f, HEq (l (left f)) (r (right f)))
    (q : DeclarationAmalgam left right) : X q :=
  Quot.hrecOn (motive := X) q (fun a => Sum.casesOn a l r) (by
    rintro _ _ ⟨f, rfl, rfl⟩
    exact agree f)

/-- An inclusion of the common declarations into the right endpoint prevents
distinct left declarations from becoming equal in the amalgam. -/
theorem DeclarationAmalgam.left_injective {F A B : Type u} (left : F → A) (right : F → B)
    (inj : Function.Injective right) : Function.Injective (DeclarationAmalgam.left left right) := by
  intro a b e
  let retract := DeclarationAmalgam.desc (left := left) (right := right) id
    (Function.extend right left (fun _ => a)) (fun f => (inj.extend_apply _ _ f).symm)
  exact congrArg retract e

/-- An inclusion into the left endpoint preserves distinct right declarations. -/
theorem DeclarationAmalgam.right_injective {F A B : Type u} (left : F → A) (right : F → B)
    (inj : Function.Injective left) : Function.Injective (DeclarationAmalgam.right left right) := by
  intro a b e
  let retract := DeclarationAmalgam.desc (left := left) (right := right)
    (Function.extend left right (fun _ => a)) id (fun f => inj.extend_apply _ _ f)
  exact congrArg retract e

namespace SharedSignature

variable {S T : Signature.{u}} (fixed : SharedSignature S T)

/-- The sort names of the comparison presentation. -/
abbrev SortName := DeclarationAmalgam fixed.left.onSort fixed.right.onSort

/-- Embed a source sort, identifying its fixed part with the target copy. -/
def leftSort : S.SortType → fixed.SortName :=
  DeclarationAmalgam.left fixed.left.onSort fixed.right.onSort

/-- Embed a target sort, identifying its fixed part with the source copy. -/
def rightSort : T.SortType → fixed.SortName :=
  DeclarationAmalgam.right fixed.left.onSort fixed.right.onSort

/-- Variable source sorts are precisely those outside the fixed subsignature. -/
abbrev VariableSort := {s : S.SortType // s ∉ Set.range fixed.left.onSort}

/-- Retype an endpoint arity into the shared sort universe. -/
def mapArity {A B : Type u} (f : A → B) (a : Arity A) : Arity B :=
  ⟨a.inputs.map f, f a.output⟩

/-- The fixed source and target names agree literally in the sort amalgam. -/
theorem sharedSort (s : fixed.signature.SortType) :
    fixed.leftSort (fixed.left.onSort s) = fixed.rightSort (fixed.right.onSort s) :=
  DeclarationAmalgam.shared _ _ _

/-- The argument positions of a fixed primitive have the same amalgamated names. -/
private theorem sharedInputs (Γ : List fixed.signature.SortType) :
    (Γ.map fixed.left.onSort).map fixed.leftSort = (Γ.map fixed.right.onSort).map fixed.rightSort := by
  simpa only [List.map_map] using
    congrArg (fun f => Γ.map f) (funext fixed.sharedSort)

/-- The common arguments and result determine the same amalgamated arity. -/
private theorem sharedArity (a : Arity fixed.signature.SortType) :
    mapArity fixed.leftSort (mapArity fixed.left.onSort a) =
      mapArity fixed.rightSort (mapArity fixed.right.onSort a) := by
  unfold mapArity
  rw [fixed.sharedInputs, fixed.sharedSort]

/-- Shared total symbols carry one well-defined amalgamated arity. -/
def totalArity : DeclarationAmalgam fixed.left.onTotal fixed.right.onTotal → Arity fixed.SortName :=
  DeclarationAmalgam.desc (fun f => mapArity fixed.leftSort (S.totalArity f))
    (fun f => mapArity fixed.rightSort (T.totalArity f)) (by
    intro f
    dsimp only
    rw [← fixed.left.totalArity, ← fixed.right.totalArity]
    exact fixed.sharedArity (fixed.signature.totalArity f))

/-- Shared relations carry one well-defined list of argument sorts. -/
def relInputs : DeclarationAmalgam fixed.left.onRel fixed.right.onRel → List fixed.SortName :=
  DeclarationAmalgam.desc (fun f => (S.relInputs f).map fixed.leftSort)
    (fun f => (T.relInputs f).map fixed.rightSort) (by
    intro f
    dsimp only
    rw [← fixed.left.relInputs, ← fixed.right.relInputs]
    exact fixed.sharedInputs (fixed.signature.relInputs f))

/-- The specified domain and value of a shared partial primitive use its common arity. -/
def partialArity : DeclarationAmalgam fixed.left.onPartial fixed.right.onPartial → Arity fixed.SortName :=
  DeclarationAmalgam.desc (fun f => mapArity fixed.leftSort (S.partialArity f))
    (fun f => mapArity fixed.rightSort (T.partialArity f)) (by
    intro f
    dsimp only
    rw [← fixed.left.partialArity, ← fixed.right.partialArity]
    exact fixed.sharedArity (fixed.signature.partialArity f))

/-- Shared quantities retain the same argument positions and value sort. -/
def quantityArity : DeclarationAmalgam fixed.left.onQuantity fixed.right.onQuantity → Arity fixed.SortName :=
  DeclarationAmalgam.desc (fun f => mapArity fixed.leftSort (S.quantityArity f))
    (fun f => mapArity fixed.rightSort (T.quantityArity f)) (by
    intro f
    dsimp only
    rw [← fixed.left.quantityArity, ← fixed.right.quantityArity]
    exact fixed.sharedArity (fixed.signature.quantityArity f))

/-- Construction 7.5: the actual primitive comparison signature, with one
additional symbol `H_s` per variable source sort. -/
def comparisonSignature (onSort : S.SortType → T.SortType) : Signature.{u} where
  SortType := fixed.SortName
  Total := DeclarationAmalgam fixed.left.onTotal fixed.right.onTotal ⊕ fixed.VariableSort
  Rel := DeclarationAmalgam fixed.left.onRel fixed.right.onRel
  Partial := DeclarationAmalgam fixed.left.onPartial fixed.right.onPartial
  Quantity := DeclarationAmalgam fixed.left.onQuantity fixed.right.onQuantity
  totalArity := Sum.elim fixed.totalArity
    (fun s => ⟨[fixed.leftSort s.val], fixed.rightSort (onSort s.val)⟩)
  relInputs := fixed.relInputs
  partialArity := fixed.partialArity
  quantityArity := fixed.quantityArity

/-- Independent source declarations stay independent when the shared part is
a genuine subsignature, as required in Construction 7.5. -/
theorem leftSort_injective (closed : fixed.IsSubsignature) : Function.Injective fixed.leftSort :=
  DeclarationAmalgam.left_injective _ _ closed.2.1

/-- Independent target declarations stay independent under the same hypothesis. -/
theorem rightSort_injective (closed : fixed.IsSubsignature) : Function.Injective fixed.rightSort :=
  DeclarationAmalgam.right_injective _ _ closed.1.1

end SharedSignature

/-- The translated terms/formulas of a fixed interpretation must also keep
the chosen derivation trees; merely retaining syntactic translation support
would not suffice for Setting 7.1. -/
def IsTranslationContextPair {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory)
    (U₀ : DeclarationContext P) (U₁ : DeclarationContext Q) : Prop :=
  (∀ s, Declaration.sort s ∈ U₀.declarations →
    Declaration.sort (u.onSort s) ∈ U₁.declarations) ∧
  (∀ f, Declaration.total f ∈ U₀.declarations →
    Declaration.derivation (u.total f) ⊆ U₁.declarations) ∧
  (∀ r, Declaration.relation r ∈ U₀.declarations →
    Declaration.formula (u.translation.relation r) ⊆ U₁.declarations) ∧
  (∀ p, Declaration.partialOp p ∈ U₀.declarations →
    Declaration.derivation (u.partialDefined p) ⊆ U₁.declarations ∧
    Declaration.derivation (u.definedPartial p) ⊆ U₁.declarations) ∧
  (∀ q, Declaration.quantity q ∈ U₀.declarations →
    Declaration.derivation (u.quantity q) ⊆ U₁.declarations) ∧
  (∀ name : P.theory.LawName, Declaration.law name.val ∈ U₀.declarations →
    Declaration.derivation (u.preserves name) ⊆ U₁.declarations)

/-- Every full pair retains the translation and all its chosen proof trees. -/
theorem full_translationContextPair {P Q : PrimitivePresentation.{u}}
    (u : Interpretation P.theory Q.theory) :
    IsTranslationContextPair u (DeclarationContext.full P) (DeclarationContext.full Q) := by
  simp [IsTranslationContextPair, DeclarationContext.full]

section Mixed

variable {sig : Signature.{u}} {C : Cat.{v,w}} {Object : Type t}
variable (rule : StructureRule.{u,v,w,t,h,d} sig C Object)
variable {D : Type z} [Category.{vd} D] (pullback : D ⥤ rule.Category)

/-- Independent endpoints and arbitrary allowable carrier maps in Construction
7.5. In an application `Object` consists of the independently lawful admitted
models of the selected mode, not models of the expanded signature. -/
structure MixedData where
  /-- The independent source model. -/
  source : rule.Category
  /-- The independent target model. -/
  target : D
  /-- The interpretation of each added comparison symbol. -/
  map (s : sig.SortType) : rule.carrier source s ⟶ rule.carrier (pullback.obj target) s

/-- Construction 7.5's preservation equations interpreted in the selected
ambient category: total operations, relations, domains, partial values and
quantities. Fixed observations are primitives with a fixed value sort. -/
def IsMixed (x : MixedData rule pullback) : Prop := rule.Preserves x.map

/-- A mixed interpretation is primitive map data satisfying the preservation
equations, rather than an independently supplied semantic arrow. -/
abbrev MixedInterpretation := {x : MixedData rule pullback // IsMixed rule pullback x}

/-- Recover the semantic arrow from the primitive equations, retaining every
allowable carrier map. -/
def mixedArrow (x : MixedInterpretation rule pullback) :
    x.val.source ⟶ pullback.obj x.val.target := ⟨x.val.map, x.property⟩

/-- Construction 7.5: read independent endpoints and their reconstructed arrow
as an object of the ordinary comma category. -/
def mixedComma (x : MixedInterpretation rule pullback) : Comma (𝟭 rule.Category) pullback :=
  ⟨x.val.source, x.val.target, mixedArrow rule pullback x⟩

/-- Construction 7.5: invertible comparisons are exactly invertible commuting
squares between the primitive mixed interpretations. -/
abbrev MixedGroupoid := InducedCategory (Core (Comma (𝟭 rule.Category) pullback))
  (fun x : MixedInterpretation rule pullback => (⟨mixedComma rule pullback x⟩ : Core _))

/-- The faithful readout uses all comma squares; no comparison is omitted. -/
def mixedReadout : MixedGroupoid rule pullback ⥤ Core (Comma (𝟭 rule.Category) pullback) :=
  inducedFunctor _

/-- A semantic arrow gives the raw comparison-symbol values and their actual
primitive preservation proofs. -/
def mixedOfComma (x : Comma (𝟭 rule.Category) pullback) : MixedInterpretation rule pullback :=
  ⟨⟨x.left, x.right, x.hom.val⟩, x.hom.property⟩

/-- Theorem 7.6: reading and rebuilding a mixed object does not change it. -/
theorem mixedOfComma_mixedComma (x : MixedInterpretation rule pullback) :
    mixedOfComma rule pullback (mixedComma rule pullback x) = x := rfl

/-- Theorem 7.6: every semantic arrow is recovered with both endpoints fixed. -/
theorem mixedComma_mixedOfComma (x : Comma (𝟭 rule.Category) pullback) :
    mixedComma rule pullback (mixedOfComma rule pullback x) = x := rfl

/-- Send each invertible endpoint square to the comparison between the
primitive interpretations recovered from its source and target. -/
def mixedInverse : Core (Comma (𝟭 rule.Category) pullback) ⥤ MixedGroupoid rule pullback where
  obj x := mixedOfComma rule pullback x.of
  map f := InducedCategory.homMk f

/-- The equivalence in Theorem 7.6 with the explicit inverse evaluating
every variable at the corresponding component of the semantic map. -/
noncomputable def mixedEquivalence :
    MixedGroupoid rule pullback ≌ Core (Comma (𝟭 rule.Category) pullback) :=
  CategoryTheory.Equivalence.mk (mixedReadout rule pullback) (mixedInverse rule pullback) (Iso.refl _) (Iso.refl _)

/-- Theorem 7.6: the primitive readout recovers every object and every
invertible comparison square of the independent semantic endpoints. -/
theorem mixedReadout_isEquivalence : (mixedReadout rule pullback).IsEquivalence :=
  (mixedEquivalence rule pullback).isEquivalence_functor

/-- The strict endpoint fiber is the entire semantic Hom set, not merely an
isomorphism class or a distinguished class of maps. -/
def strictMixedFiber (A : rule.Category) (B : D) :=
  {H : ∀ s, rule.carrier A s ⟶ rule.carrier (pullback.obj B) s // rule.Preserves H}

/-- Theorem 7.6's strict endpoint recovery, including noninvertible maps. -/
def strictMixedFiberEquiv (A : rule.Category) (B : D) :
    strictMixedFiber rule pullback A B ≃ (A ⟶ pullback.obj B) := Equiv.refl _

end Mixed

section SharedMixed

variable {sig targetSig : Signature.{u}} {C : Cat.{v,w}} {Object : Type t}
variable (rule : StructureRule.{u,v,w,t,h,d} sig C Object)
variable {D : Type z} [Category.{vd} D] (pullback : D ⥤ rule.Category)
variable (shared : SharedSignature sig targetSig)

/-- Independent endpoint categories with the prescribed common fixed carrier.
The equality is obtained from their fixed reducts, not from a candidate map. -/
def FixedCarrierAgreement : Prop := ∀ (A : rule.Category) (B : D) (s : sig.SortType),
  s ∈ Set.range shared.left.onSort → rule.carrier A s = rule.carrier (pullback.obj B) s

/-- Construction 7.5's extra declarations are interpreted only at the actual
new symbols of `comparisonSignature`; fixed sorts have no such symbol. -/
structure ComparisonSymbolData where
  /-- The independent admitted source endpoint, including its primitive values. -/
  source : rule.Category
  /-- The independent admitted target endpoint, including its primitive values. -/
  target : D
  /-- Interpret exactly the newly declared `H_s` symbols. -/
  value (s : shared.VariableSort) :
    rule.carrier source s.val ⟶ rule.carrier (pullback.obj target) s.val

/-- The actual name of the added comparison symbol in Construction 7.5. -/
def comparisonSymbol (onSort : sig.SortType → targetSig.SortType)
    (s : shared.VariableSort) : (shared.comparisonSignature onSort).Total := Sum.inr s

/-- Reading the added symbol recovers its assigned allowable map. -/
def comparisonSymbolValue (x : ComparisonSymbolData rule pullback shared)
    (s : shared.VariableSort) :
    rule.carrier x.source s.val ⟶ rule.carrier (pullback.obj x.target) s.val :=
  x.value s

/-- The syntax being evaluated is precisely the newly declared unary map
from the source copy to the translated target sort. -/
theorem comparisonSymbol_arity (onSort : sig.SortType → targetSig.SortType)
    (s : shared.VariableSort) :
    (shared.comparisonSignature onSort).totalArity (comparisonSymbol shared onSort s) =
      ⟨[shared.leftSort s.val], shared.rightSort (onSort s.val)⟩ := rfl

/-- Recover the full state family by interpreting the variable symbols and
using the prescribed identity at every shared fixed sort. -/
noncomputable def comparisonCarrierMap
    (fixed : FixedCarrierAgreement rule pullback shared)
    (x : ComparisonSymbolData rule pullback shared) (s : sig.SortType) :
    rule.carrier x.source s ⟶ rule.carrier (pullback.obj x.target) s := by
  classical
  exact if hs : s ∈ Set.range shared.left.onSort then eqToHom (fixed x.source x.target s hs)
    else x.value ⟨s, hs⟩

/-- At a fixed sort, the interpretation of the comparison is the prescribed
identity between the two names for the common carrier. -/
theorem comparisonCarrierMap_fixed (fixed : FixedCarrierAgreement rule pullback shared)
    (x : ComparisonSymbolData rule pullback shared) (s : sig.SortType)
    (hs : s ∈ Set.range shared.left.onSort) :
    comparisonCarrierMap rule pullback shared fixed x s = eqToHom (fixed x.source x.target s hs) := by
  simp only [comparisonCarrierMap, dif_pos hs]

/-- At a variable sort, reading its added symbol gives exactly its assigned map. -/
theorem comparisonCarrierMap_variable (fixed : FixedCarrierAgreement rule pullback shared)
    (x : ComparisonSymbolData rule pullback shared) (s : shared.VariableSort) :
    comparisonCarrierMap rule pullback shared fixed x s.val = x.value s := by
  simp only [comparisonCarrierMap, dif_neg s.property]

/-- The primitive mixed equations of Construction 7.5, imposed after the
independent endpoint structures and new-symbol interpretation are specified. -/
def SatisfiesComparison
    (fixed : FixedCarrierAgreement rule pullback shared)
    (x : ComparisonSymbolData rule pullback shared) : Prop :=
  let A := x.source
  let B := pullback.obj x.target
  let H := comparisonCarrierMap rule pullback shared fixed x
  (∀ op, rule.total A op ≫ rule.view.map (H _) =
    (rule.input (sig.totalArity op).inputs).map H ≫ rule.total B op) ∧
  (∀ r, ∃ k : (rule.relation A r : rule.Ambient) ⟶ (rule.relation B r : rule.Ambient),
    k ≫ (rule.relation B r).arrow = (rule.relation A r).arrow ≫ (rule.input _).map H) ∧
  (∀ p, ∃ k : (rule.domain A p : rule.Ambient) ⟶ (rule.domain B p : rule.Ambient),
    k ≫ (rule.domain B p).arrow = (rule.domain A p).arrow ≫ (rule.input _).map H) ∧
  (∀ p (k : (rule.domain A p : rule.Ambient) ⟶ (rule.domain B p : rule.Ambient)),
    k ≫ (rule.domain B p).arrow = (rule.domain A p).arrow ≫ (rule.input _).map H →
    k ≫ rule.partialValue B p = rule.partialValue A p ≫ rule.view.map (H _)) ∧
  (∀ q, rule.quantity A q ≫ rule.view.map (H _) =
    (rule.input (sig.quantityArity q).inputs).map H ≫ rule.quantity B q) ∧
  (∀ op (hs : (sig.totalArity op).output ∈ Set.range shared.left.onSort),
    rule.total A op ≫ rule.view.map (eqToHom (fixed A x.target _ hs)) =
      (rule.input (sig.totalArity op).inputs).map H ≫ rule.total B op)

/-- Construction 7.5's six primitive diagrams characterize semantic
preservation. The domain monomorphism makes its factor unique, so its value
equation is independent of the chosen factor. Observations are the unary
total primitives into the common fixed value sorts of Definition 2.2. -/
theorem satisfiesComparison_iff_preserves
    (fixed : FixedCarrierAgreement rule pullback shared)
    (x : ComparisonSymbolData rule pullback shared) :
    SatisfiesComparison rule pullback shared fixed x ↔
      rule.Preserves (comparisonCarrierMap rule pullback shared fixed x) := by
  constructor
  · rintro ⟨ops, rels, domains, values, quantities, _⟩
    refine ⟨ops, rels, ?_, quantities⟩
    intro p
    obtain ⟨k, hk⟩ := domains p
    exact ⟨k, hk, values p k hk⟩
  · intro h
    refine ⟨h.total, h.relation, ?_, ?_, h.quantity, ?_⟩
    · intro p
      obtain ⟨k, hk, _⟩ := h.partialOp p
      exact ⟨k, hk⟩
    · intro p k hk
      obtain ⟨l, hl, hv⟩ := h.partialOp p
      have same := (cancel_mono (rule.domain (pullback.obj x.target) p).arrow).mp (hk.trans hl.symm)
      exact same.symm ▸ hv
    · intro op hs
      have square := h.total op
      rw [comparisonCarrierMap_fixed rule pullback shared fixed x _ hs] at square
      exact square

/-- The two cases of the Part I quantity declaration have precisely their
declared preservation laws. A partial quantity carries both the factor
through its target domain and the value equation on this factor. -/
theorem satisfiesComparison_quantity
    (fixed : FixedCarrierAgreement rule pullback shared)
    (x : ComparisonSymbolData rule pullback shared) (hx : SatisfiesComparison rule pullback shared fixed x)
    (q : Quantities.QuantityDeclaration sig) :
    let A := x.source
    let B := pullback.obj x.target
    let H := comparisonCarrierMap rule pullback shared fixed x
    match q with
    | .total name => rule.quantity A name ≫ rule.view.map (H _) =
        (rule.input (sig.quantityArity name).inputs).map H ≫ rule.quantity B name
    | .partialOp name =>
        ∃ k : (rule.domain A name : rule.Ambient) ⟶ (rule.domain B name : rule.Ambient),
          k ≫ (rule.domain B name).arrow = (rule.domain A name).arrow ≫ (rule.input _).map H ∧
          k ≫ rule.partialValue B name = rule.partialValue A name ≫ rule.view.map (H _) := by
  have preserves := (satisfiesComparison_iff_preserves rule pullback shared fixed x).mp hx
  cases q with
  | total name => exact preserves.quantity name
  | partialOp name => exact preserves.partialOp name

/-- Construction 7.5's mixed interpretation of the actual extra symbols and
preservation formulas. It imposes no local splitting of the new map. -/
abbrev SharedMixedInterpretation (fixed : FixedCarrierAgreement rule pullback shared) :=
  {x : ComparisonSymbolData rule pullback shared // SatisfiesComparison rule pullback shared fixed x}

/-- Evaluate the primitive comparison presentation, rebuilding all fixed and
variable components before constructing its semantic arrow. -/
noncomputable def readSharedMixed (fixed : FixedCarrierAgreement rule pullback shared)
    (x : SharedMixedInterpretation rule pullback shared fixed) : MixedInterpretation rule pullback :=
  ⟨⟨x.val.source, x.val.target, comparisonCarrierMap rule pullback shared fixed x.val⟩,
    (satisfiesComparison_iff_preserves rule pullback shared fixed x.val).mp x.property⟩

/-- The prescribed fixed components of a full semantic state family. -/
def FixesShared (fixed : FixedCarrierAgreement rule pullback shared)
    {A : rule.Category} {B : D} (h : A ⟶ pullback.obj B) : Prop :=
  ∀ (s : sig.SortType) (hs : s ∈ Set.range shared.left.onSort),
    h.val s = eqToHom (fixed A B s hs)

/-- Reading an actual comparison interpretation fixes every shared sort. -/
theorem readSharedMixed_fixes (fixed : FixedCarrierAgreement rule pullback shared)
    (x : SharedMixedInterpretation rule pullback shared fixed) :
    FixesShared rule pullback shared fixed (mixedArrow rule pullback (readSharedMixed rule pullback shared fixed x)) :=
  comparisonCarrierMap_fixed rule pullback shared fixed x.val

/-- Read the variable comparison-symbol values from a semantic map. -/
def symbolDataOfHom {A : rule.Category} {B : D} (h : A ⟶ pullback.obj B) :
    ComparisonSymbolData rule pullback shared := ⟨A, B, fun s => h.val s.val⟩

/-- Theorem 7.6: symbol reading followed by primitive evaluation recovers every
component of every semantic map, including the shared identity components. -/
theorem comparisonCarrierMap_symbolDataOfHom
    (fixed : FixedCarrierAgreement rule pullback shared)
    {A : rule.Category} {B : D} (h : A ⟶ pullback.obj B)
    (fixes : FixesShared rule pullback shared fixed h) :
    comparisonCarrierMap rule pullback shared fixed (symbolDataOfHom rule pullback shared h) = h.val := by
  funext s
  by_cases hs : s ∈ Set.range shared.left.onSort
  · exact (comparisonCarrierMap_fixed rule pullback shared fixed _ s hs).trans (fixes s hs).symm
  · exact comparisonCarrierMap_variable rule pullback shared fixed _ ⟨s, hs⟩

/-- Theorem 7.6's full strict-fiber recovery from actual variable-symbol
valuations; this is not a reflexive rephrasing of a semantic Hom type. -/
noncomputable def sharedStrictFiberEquiv
    (fixed : FixedCarrierAgreement rule pullback shared) (A : rule.Category) (B : D) :
    {H : ∀ s : shared.VariableSort, rule.carrier A s.val ⟶ rule.carrier (pullback.obj B) s.val //
      SatisfiesComparison rule pullback shared fixed ⟨A, B, H⟩} ≃
      {h : A ⟶ pullback.obj B // FixesShared rule pullback shared fixed h} where
  toFun H := ⟨⟨comparisonCarrierMap rule pullback shared fixed ⟨A, B, H.val⟩,
    (satisfiesComparison_iff_preserves rule pullback shared fixed _).mp H.property⟩,
    comparisonCarrierMap_fixed rule pullback shared fixed _⟩
  invFun h := ⟨fun s => h.val.val s.val, by
    apply (satisfiesComparison_iff_preserves rule pullback shared fixed _).mpr
    change rule.Preserves (comparisonCarrierMap rule pullback shared fixed
      (symbolDataOfHom rule pullback shared h.val))
    rw [comparisonCarrierMap_symbolDataOfHom rule pullback shared fixed h.val h.property]
    exact h.val.property⟩
  left_inv H := Subtype.ext (funext (comparisonCarrierMap_variable rule pullback shared fixed _))
  right_inv h := Subtype.ext (Subtype.ext
    (comparisonCarrierMap_symbolDataOfHom rule pullback shared fixed h.val h.property))

/-- The endpoint category of fixed models uses identity maps at the shared
sorts, as specified in Definition 2.2 and Setting 7.1. This property concerns
the allowed endpoint maps, independently of a candidate change. -/
def EndpointMapsFixShared : Prop :=
  ∀ {A A' : rule.Category} (a : A ⟶ A') (s : sig.SortType)
    (_hs : s ∈ Set.range shared.left.onSort),
    ∃ same : rule.carrier A s = rule.carrier A' s, a.val s = eqToHom same

/-- Definition 2.2 fixes the components of every arrow between admitted
fixed endpoints, including the arrow into an interpreted target. -/
theorem fixesShared_of_endpointMapsFixShared
    (fixed : FixedCarrierAgreement rule pullback shared) (fixedMaps : EndpointMapsFixShared rule shared)
    {A : rule.Category} {B : D} (h : A ⟶ pullback.obj B) :
    FixesShared rule pullback shared fixed h := by
  intro s hs
  obtain ⟨_, he⟩ := fixedMaps h s hs
  exact he

/-- Theorem 7.6 identifies the independent assignments to the actual added
symbols with the entire Hom type in a category of fixed endpoints. -/
noncomputable def sharedStrictFiberHomEquiv (fixed : FixedCarrierAgreement rule pullback shared)
    (fixedMaps : EndpointMapsFixShared rule shared) (A : rule.Category) (B : D) :
    {H : ∀ s : shared.VariableSort, rule.carrier A s.val ⟶ rule.carrier (pullback.obj B) s.val //
      SatisfiesComparison rule pullback shared fixed ⟨A, B, H⟩} ≃ (A ⟶ pullback.obj B) :=
  (sharedStrictFiberEquiv rule pullback shared fixed A B).trans
    (Equiv.subtypeUnivEquiv (fixesShared_of_endpointMapsFixShared rule pullback shared fixed fixedMaps))

/-- The primitive shared-symbol interpretations with all the endpointwise
invertible comparison squares allowed by the fixed semantic categories. -/
abbrev SharedMixedGroupoid (fixed : FixedCarrierAgreement rule pullback shared) :=
  InducedCategory (Core (Comma (𝟭 rule.Category) pullback))
    (fun x : SharedMixedInterpretation rule pullback shared fixed =>
      (⟨mixedComma rule pullback (readSharedMixed rule pullback shared fixed x)⟩ : Core _))

/-- Read the actual comparison signature into the semantic change groupoid. -/
noncomputable def sharedMixedReadout (fixed : FixedCarrierAgreement rule pullback shared) :
    SharedMixedGroupoid rule pullback shared fixed ⥤ Core (Comma (𝟭 rule.Category) pullback) :=
  inducedFunctor _

/-- Theorem 7.6 for genuinely fixed endpoint categories: all maps and all
comparisons are recovered from the actual variable comparison symbols. -/
theorem sharedMixedReadout_isEquivalence
    (fixed : FixedCarrierAgreement rule pullback shared)
    (fixedMaps : EndpointMapsFixShared rule shared) :
    (sharedMixedReadout rule pullback shared fixed).IsEquivalence := by
  let F := sharedMixedReadout rule pullback shared fixed
  refine { faithful := (fullyFaithfulInducedFunctor _).faithful,
           full := (fullyFaithfulInducedFunctor _).full, essSurj := F.essSurj_of_surj ?_ }
  rintro ⟨⟨A, B, h⟩⟩
  let e := sharedStrictFiberHomEquiv rule pullback shared fixed fixedMaps A B
  let H := e.symm h
  refine ⟨⟨⟨A, B, H.val⟩, H.property⟩, ?_⟩
  exact congrArg (fun g : A ⟶ pullback.obj B =>
    (⟨⟨A, B, g⟩⟩ : Core (Comma (𝟭 rule.Category) pullback))) (e.apply_symm_apply h)

end SharedMixed

section Transport

variable {sig₀ : Signature.{u}} {C₀ : Cat.{v,w}} {O₀ : Type t}
variable {sig₁ : Signature.{u'}} {C₁ : Cat.{v',w'}} {O₁ : Type t'}
variable (r₀ : StructureRule.{u,v,w,t,h,d} sig₀ C₀ O₀)
variable (r₁ : StructureRule.{u',v',w',t',h',d'} sig₁ C₁ O₁)
variable {D₀ : Type z} [Category.{vd} D₀] {D₁ : Type z'} [Category.{vd'} D₁]
variable (P₀ : D₀ ⥤ r₀.Category) (P₁ : D₁ ⥤ r₁.Category)
variable (L : r₀.Category ⥤ r₁.Category) (R : D₀ ⥤ D₁)
variable (χ : P₀ ⋙ L ≅ R ⋙ P₁)

/-- Transport a semantic comparison by the actual coefficient/context
functors and the supplied interchange component of Setting 7.1. -/
def commaTransport : Comma (𝟭 r₀.Category) P₀ ⥤ Comma (𝟭 r₁.Category) P₁ where
  obj x := ⟨L.obj x.left, R.obj x.right, L.map x.hom ≫ χ.hom.app x.right⟩
  map f :=
    { left := L.map f.left
      right := R.map f.right
      w := by
        change L.map f.left ≫ L.map _ ≫ χ.hom.app _ =
          (L.map _ ≫ χ.hom.app _) ≫ P₁.map (R.map f.right)
        have square := congrArg L.map f.w
        change L.map (f.left ≫ _) = L.map (_ ≫ P₀.map f.right) at square
        rw [L.map_comp, L.map_comp] at square
        rw [← Category.assoc, square, Category.assoc, Category.assoc]
        exact congrArg (fun g => L.map _ ≫ g) (χ.hom.naturality f.right) }
  map_id X := Comma.hom_ext _ _ (L.map_id X.left) (R.map_id X.right)
  map_comp f g := Comma.hom_ext _ _ (L.map_comp f.left g.left) (R.map_comp f.right g.right)

/-- Construction 7.5 transports the primitive comparison values by reading
the same transported carrier maps; both endpoints remain independent. -/
def mixedTransport : MixedGroupoid r₀ P₀ ⥤ MixedGroupoid r₁ P₁ where
  obj x := mixedOfComma r₁ P₁
    ((commaTransport r₀ r₁ P₀ P₁ L R χ).obj (mixedComma r₀ P₀ x))
  map f := InducedCategory.homMk
    ((commaTransport r₀ r₁ P₀ P₁ L R χ).core.map f.hom)
  map_id _ := InducedCategory.hom_ext ((commaTransport r₀ r₁ P₀ P₁ L R χ).core.map_id _)
  map_comp f g := InducedCategory.hom_ext
    ((commaTransport r₀ r₁ P₀ P₁ L R χ).core.map_comp f.hom g.hom)

/-- Theorem 7.6: primitive evaluation and semantic transport commute on every
object and comparison, including the actual interchange `χ` component. -/
def mixedReadout_naturality :
    mixedTransport r₀ r₁ P₀ P₁ L R χ ⋙ mixedReadout r₁ P₁ ≅
      mixedReadout r₀ P₀ ⋙ (commaTransport r₀ r₁ P₀ P₁ L R χ).core :=
  NatIso.ofComponents (fun x => Core.isoMk (Iso.refl _)) (by
    intro x y f
    exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The semantic state map transported from a mixed object is exactly
`B(h)` followed by the interchange comparison, as in the proof of 7.6. -/
theorem commaTransport_hom (x : Comma (𝟭 r₀.Category) P₀) :
    ((commaTransport r₀ r₁ P₀ P₁ L R χ).obj x).hom = L.map x.hom ≫ χ.hom.app x.right := rfl

end Transport

end SHIGURE.SemanticChanges
