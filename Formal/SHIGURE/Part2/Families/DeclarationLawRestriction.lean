import Formal.SHIGURE.Part2.Families.StructuredDescent
import Formal.SHIGURE.Part2.Families.SchemeLawExamples

/-! # Restriction retaining only the selected written Laws

Chapter 3, Proposition 3.2 and Chapter 6, Lemma 6.2: declaration
restriction can forget Law names as well as primitive names. The source
and target written Law families therefore have independent indices.

## Implementation notes

The restriction input contains only maps of Law names and equalities of
actual typed syntax. In particular it does not contain semantic Law
preservation. Dependent polynomial syntax is compared as a sigma type,
so its ordered inputs, output sort and both expressions are compared
together. The natural comparison uses the existing actual module sheaf
pullback comparison, on the full categories of preserving maps.
-/

namespace SHIGURE.RealizationFamilies

open AlgebraicGeometry CategoryTheory Opposite SchemeDescent TensorRealization

noncomputable section

universe u

variable {k : Type u} [CommRing k] {small large : Signature.{u}}

/-- Syntax data for Proposition 3.2, permitting independent retained Law
indices. Implementation notes: the equalities compare written expressions,
not their evaluations; forgetting a Law needs no inverse index map. -/
structure LawPresentationRestriction (names : SignatureNames small large)
    (Q : AffineLawPresentation k small) (P : AffineLawPresentation k large) where
  /-- The ambient name of a retained tensor equation. -/
  tensorIndex : Q.tensorIndex → P.tensorIndex
  /-- The ambient tensor text is the renamed retained text. -/
  tensorSyntax : ∀ i, P.tensorLaw (tensorIndex i) = (Q.tensorLaw i).rename names
  /-- The ambient name of a retained polynomial equation. -/
  polynomialIndex : Q.polynomialIndex → P.polynomialIndex
  /-- Ordered input types, output type and actual polynomial text agree. -/
  polynomialSyntax : ∀ i,
    (⟨P.inputs (polynomialIndex i), P.output (polynomialIndex i),
      P.polynomialLaw (polynomialIndex i)⟩ :
      Σ Γ : List large.SortType, Σ s : large.SortType, PolynomialLaw k large Γ s) =
    ⟨(Q.inputs i).map names.onSort, names.onSort (Q.output i),
      (Q.polynomialLaw i).rename names⟩

/-- API for polynomial syntax comparison: equality of typed syntax implies
equality of universal satisfaction at every coefficient map. -/
private theorem polynomial_holds_of_syntax {R : Type u} [CommRing R]
    {sig : Signature.{u}} {Γ Δ : List sig.SortType} {s t : sig.SortType}
    {a : PolynomialLaw k sig Γ s} {b : PolynomialLaw k sig Δ t}
    (same : (⟨Γ, s, a⟩ : Σ Γ, Σ s, PolynomialLaw k sig Γ s) = ⟨Δ, t, b⟩)
    (c : k →+* R) (A : TensorStructure R sig) : a.Holds c A ↔ b.Holds c A := by
  cases same
  rfl

/-- Proposition 3.2 for the scheme interpretation of Definition 6.1:
Law preservation is derived from actual syntax and ambient satisfaction. -/
theorem LawPresentationRestriction.satisfiesSchemeLaws
    {names : SignatureNames small large} {Q : AffineLawPresentation k small}
    {P : AffineLawPresentation k large} (r : LawPresentationRestriction names Q P)
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k))
    (A : SchemeTensorStructure X large) (h : SatisfiesSchemeLaws P b A) :
    SatisfiesSchemeLaws Q b (schemeStructureRestriction names A) := by
  intro U
  rw [sectionsStructure_restriction]
  constructor
  · intro i
    have law := h.tensor U (r.tensorIndex i)
    rw [r.tensorSyntax i, ← TensorLaw.rename_mapScalars] at law
    exact (TensorLaw.holds_rename_iff names _ _).mp law
  · intro i
    have law := (polynomial_holds_of_syntax (r.polynomialSyntax i)
      (sectionBaseMap b U.1) (sectionsStructure A U.1)).mp
      (h.polynomial U (r.polynomialIndex i))
    exact (PolynomialLaw.Holds_rename_iff names (Q.polynomialLaw i)
      (sectionBaseMap b U.1) (sectionsStructure A U.1)).mp law

/-- The full realization restriction functor in Proposition 3.2. All
preserving maps are retained, and ranks are reindexed by the actual names. -/
@[simps! obj_obj_carrier map_hom_onSort]
def lawDeclarationRestriction {names : SignatureNames small large}
    {Q : AffineLawPresentation k small} {P : AffineLawPresentation k large}
    (r : LawPresentationRestriction names Q P) (n : large.SortType → ℕ)
    {X : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) :
    SchemeRealization P n b ⥤ SchemeRealization Q (n ∘ names.onSort) b where
  obj A := ⟨schemeStructureRestriction names A.obj,
    ⟨fun s => A.property.1 (names.onSort s), r.satisfiesSchemeLaws b A.obj A.property.2⟩⟩
  map m := ObjectProperty.homMk (schemeStructureRestrictionMap names m.hom)
  map_id A := ObjectProperty.hom_ext _
    ((schemeStructureRestrictionFunctor names X).map_id A.obj)
  map_comp m n := ObjectProperty.hom_ext _
    ((schemeStructureRestrictionFunctor names X).map_comp m.hom n.hom)

/-- Lemma 6.2: general Law-forgetting declaration restriction commutes
with arbitrary coefficient pullback, naturally in every preserving map. -/
def lawDeclarationRestrictionPullbackIso {names : SignatureNames small large}
    {Q : AffineLawPresentation k small} {P : AffineLawPresentation k large}
    (r : LawPresentationRestriction names Q P) (n : large.SortType → ℕ)
    {X Y : Scheme.{u}} (b : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) :
    lawDeclarationRestriction r n b ⋙
        schemeRealizationPullback Q (n ∘ names.onSort) b f ≅
      schemeRealizationPullback P n b f ⋙ lawDeclarationRestriction r n (f ≫ b) :=
  NatIso.ofComponents (fun A =>
    { hom := ObjectProperty.homMk
        ((schemeStructureRestrictionPullbackIso names f).hom.app
          ((schemeRealizationToQuasiCoherent P n b).obj A)).hom
      inv := ObjectProperty.homMk
        ((schemeStructureRestrictionPullbackIso names f).inv.app
          ((schemeRealizationToQuasiCoherent P n b).obj A)).hom
      hom_inv_id := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => Category.id_comp _)
      inv_hom_id := ObjectProperty.hom_ext _ (SchemeTensorStructure.Hom.ext fun _ => Category.id_comp _) })
    (by
      intro A B m
      apply ObjectProperty.hom_ext
      apply SchemeTensorStructure.Hom.ext
      intro s
      exact (Category.comp_id _).trans (Category.id_comp _).symm)


/-- The typed polynomial text used by the syntax-only declaration API. -/
abbrev PolynomialLawText (k : Type u) [CommRing k] (sig : Signature.{u}) :=
  Σ Γ : List sig.SortType, Σ s : sig.SortType, PolynomialLaw k sig Γ s

/-- A declaration in Definition 6.1 has either tensor or polynomial text.
Implementation notes: this is syntax data, using the existing two ASTs. -/
abbrev WrittenLaw (k : Type u) [CommRing k] (sig : Signature.{u}) :=
  TensorLaw k sig ⊕ PolynomialLawText k sig

/-- Rename actual typed Law text, including polynomial input and output types. -/
def WrittenLaw.rename (names : SignatureNames small large) :
    WrittenLaw k small → WrittenLaw k large
  | .inl t => .inl (t.rename names)
  | .inr ⟨Γ, s, t⟩ => .inr ⟨Γ.map names.onSort, names.onSort s, t.rename names⟩

/-- Convert a named family of actual syntax into Definition 6.1's two
independent typed families. Implementation notes: indices retain their
original name and exact text, rather than choosing a semantic witness. -/
@[simps tensorIndex tensorLaw polynomialIndex inputs output polynomialLaw]
def writtenLawPresentation {ι : Type u} (writing : ι → WrittenLaw k small) :
    AffineLawPresentation k small where
  tensorIndex := {p : ι × TensorLaw k small // writing p.1 = .inl p.2}
  tensorLaw i := i.val.2
  polynomialIndex := {p : ι × PolynomialLawText k small // writing p.1 = .inr p.2}
  inputs i := i.val.2.1
  output i := i.val.2.2.1
  polynomialLaw i := i.val.2.2.2

/-- Renaming equality of actual named text generates every Law-index map
and its syntax equalities. No semantic preservation input is required. -/
def writtenLawRestriction {ι κ : Type u} (names : SignatureNames small large)
    (a : ι → WrittenLaw k small) (b : κ → WrittenLaw k large)
    (onIndex : ι → κ) (sameText : ∀ i, (a i).rename names = b (onIndex i)) :
    LawPresentationRestriction names (writtenLawPresentation a) (writtenLawPresentation b) where
  tensorIndex i := ⟨(onIndex i.val.1, i.val.2.rename names), by
    rw [← sameText, i.property]
    rfl⟩
  tensorSyntax _ := rfl
  polynomialIndex i := ⟨(onIndex i.val.1,
    ⟨i.val.2.1.map names.onSort, names.onSort i.val.2.2.1, i.val.2.2.2.rename names⟩), by
    rw [← sameText, i.property]
    rfl⟩
  polynomialSyntax _ := rfl

section Selected

variable {B : PrimitivePresentation.{u}} {U V : DeclarationContext B}

/-- The required name of the actual smaller selected presentation maps to
the same required declaration in the larger selected presentation. -/
def selectedRequiredLawOfLE (h : U ≤ V)
    (i : (DeclarationContext.Selected.presentation U).theory.LawName) :
    (DeclarationContext.Selected.presentation V).theory.LawName :=
  ⟨⟨i.val.val, h i.val.property⟩, i.property⟩

/-- Retaining a required Law preserves its actual Part I declaration name. -/
theorem selectedRequiredLawOfLE_val (h : U ≤ V)
    (i : (DeclarationContext.Selected.presentation U).theory.LawName) :
    (selectedRequiredLawOfLE h i).val.val = i.val.val := rfl

/-- Chapter 3's actual inclusion, with typed tensor/polynomial readings of
each retained required name. The input equality compares ASTs only.
Implementation notes: the name map comes from the actual selected Part I
presentations, so adding or removing a primary Law changes the indices. -/
def selectedLawRestriction (h : U ≤ V)
    (a : (DeclarationContext.Selected.presentation U).theory.LawName →
      WrittenLaw k (DeclarationContext.Selected.signature U))
    (b : (DeclarationContext.Selected.presentation V).theory.LawName →
      WrittenLaw k (DeclarationContext.Selected.signature V))
    (sameText : ∀ i, (a i).rename (DeclarationContext.Selected.namesOfLE h) =
      b (selectedRequiredLawOfLE h i)) :
    LawPresentationRestriction (DeclarationContext.Selected.namesOfLE h)
      (writtenLawPresentation a) (writtenLawPresentation b) :=
  writtenLawRestriction _ a b (selectedRequiredLawOfLE h) sameText

/-- Full realization restriction for the actual declaration-context inclusion. -/
def selectedLawDeclarationRestriction (h : U ≤ V)
    (a : (DeclarationContext.Selected.presentation U).theory.LawName →
      WrittenLaw k (DeclarationContext.Selected.signature U))
    (b : (DeclarationContext.Selected.presentation V).theory.LawName →
      WrittenLaw k (DeclarationContext.Selected.signature V))
    (sameText : ∀ i, (a i).rename (DeclarationContext.Selected.namesOfLE h) =
      b (selectedRequiredLawOfLE h i))
    (n : (DeclarationContext.Selected.signature V).SortType → ℕ)
    {X : Scheme.{u}} (base : X ⟶ Spec (CommRingCat.of k)) :
    SchemeRealization (writtenLawPresentation b) n base ⥤
      SchemeRealization (writtenLawPresentation a)
        (n ∘ (DeclarationContext.Selected.namesOfLE h).onSort) base :=
  lawDeclarationRestriction (selectedLawRestriction h a b sameText) n base

/-- Lemma 6.2 for actual `U ≤ V`: the full realization categories commute
with coefficient pullback, even when retained required Law names change. -/
def selectedLawDeclarationRestrictionPullbackIso (h : U ≤ V)
    (a : (DeclarationContext.Selected.presentation U).theory.LawName →
      WrittenLaw k (DeclarationContext.Selected.signature U))
    (b : (DeclarationContext.Selected.presentation V).theory.LawName →
      WrittenLaw k (DeclarationContext.Selected.signature V))
    (sameText : ∀ i, (a i).rename (DeclarationContext.Selected.namesOfLE h) =
      b (selectedRequiredLawOfLE h i))
    (n : (DeclarationContext.Selected.signature V).SortType → ℕ)
    {X Y : Scheme.{u}} (base : X ⟶ Spec (CommRingCat.of k)) (f : Y ⟶ X) :
    selectedLawDeclarationRestriction h a b sameText n base ⋙
        schemeRealizationPullback (writtenLawPresentation a)
          (n ∘ (DeclarationContext.Selected.namesOfLE h).onSort) base f ≅
      schemeRealizationPullback (writtenLawPresentation b) n base f ⋙
        selectedLawDeclarationRestriction h a b sameText n (f ≫ base) :=
  lawDeclarationRestrictionPullbackIso (selectedLawRestriction h a b sameText) n base f

end Selected


namespace LawForgettingExamples

open SchemeLawExamples

/-- The same actual nonempty signature on both sides of Law forgetting. -/
def identityNames : SignatureNames sectionSignature sectionSignature where
  onSort := id
  onTotal := id
  onRel := id
  onPartial := id
  onQuantity := id
  totalArity _ := rfl
  relInputs i := nomatch i
  partialArity i := nomatch i
  quantityArity i := nomatch i

/-- Forget only the nonempty vanishing Law, retaining all primitive data. -/
def noLaws : AffineLawPresentation ℤ sectionSignature where
  tensorIndex := Empty
  tensorLaw i := nomatch i
  polynomialIndex := Empty
  inputs i := nomatch i
  output i := nomatch i
  polynomialLaw i := nomatch i

/-- The syntax/index input for forgetting the sole Law has no semantic fields. -/
def forgetLaw : LawPresentationRestriction identityNames noLaws vanishingSectionLaws where
  tensorIndex i := nomatch i
  tensorSyntax i := nomatch i
  polynomialIndex i := nomatch i
  polynomialSyntax i := nomatch i

/-- The ambient family really has a named Law. -/
theorem source_law_nonempty : Nonempty vanishingSectionLaws.tensorIndex := ⟨()⟩

/-- The retained family has no Law names. -/
theorem target_law_empty : IsEmpty noLaws.tensorIndex := inferInstanceAs (IsEmpty Empty)

/-- An inverse restriction cannot create the forgotten Law: even a syntax
map would have to map its actual name into the empty retained family. -/
theorem cannot_restore_law :
    ¬ Nonempty (LawPresentationRestriction identityNames vanishingSectionLaws noLaws) := by
  rintro ⟨r⟩
  exact Empty.elim (r.tensorIndex ())

/-- The source is the nonzero rank-one arithmetic carrier with its actual
zero nullary primitive and the nonempty vanishing Law. -/
def sourceObject : SchemeRealization vanishingSectionLaws (fun _ => 1) (𝟙 _) :=
  ⟨sectionStructure 0, zeroSection_schemeRealizationProperty⟩

/-- A genuine noninvertible actual structure-preserving map in the source. -/
def sourceZeroMap : sourceObject ⟶ sourceObject := ObjectProperty.homMk
  { onSort := fun _ => 0
    preservesTotal := fun _ => by
      simp only [sourceObject, sectionStructure, Limits.comp_zero]
    preservesQuantity := fun i => nomatch i }

/-- Forgetting the Law keeps the actual carrier sheaf unchanged. -/
theorem restriction_carrier :
    ((lawDeclarationRestriction forgetLaw (fun _ => 1) (𝟙 _)).obj sourceObject).obj.carrier () =
      unitModule (Spec (CommRingCat.of ℤ)) := rfl

/-- Forgetting the Law retains the same actual nullary zero sheaf morphism. -/
theorem restriction_primitive :
    ((lawDeclarationRestriction forgetLaw (fun _ => 1) (𝟙 _)).obj sourceObject).obj.total () = 0 := by
  change (𝟙 _ ≫ (0 : unitModule (Spec (CommRingCat.of ℤ)) ⟶ _)) = 0
  exact Category.id_comp _

/-- The actual zero carrier map survives Law forgetting. -/
theorem restriction_map :
    ((lawDeclarationRestriction forgetLaw (fun _ => 1) (𝟙 _)).map sourceZeroMap).hom.onSort () = 0 := rfl

/-- Apply the general coefficient-pullback comparison to the concrete
nonempty-Law source object, over every scheme mapping to Spec ℤ. -/
def forgetLawPullbackComponent {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of ℤ)) :
    (schemeRealizationPullback noLaws (fun _ => 1) (𝟙 _) f).obj
        ((lawDeclarationRestriction forgetLaw (fun _ => 1) (𝟙 _)).obj sourceObject) ≅
      (lawDeclarationRestriction forgetLaw (fun _ => 1) (f ≫ 𝟙 _)).obj
        ((schemeRealizationPullback vanishingSectionLaws (fun _ => 1) (𝟙 _) f).obj sourceObject) :=
  (lawDeclarationRestrictionPullbackIso forgetLaw (fun _ => 1) (𝟙 _) f).app sourceObject

/-- Naturality of the concrete component applies to the actual noninvertible
source map, rather than only to the maximal subgroupoid. -/
theorem forgetLawPullback_naturality {Y : Scheme}
    (f : Y ⟶ Spec (CommRingCat.of ℤ)) :
    ((lawDeclarationRestriction forgetLaw (fun _ => 1) (𝟙 _)) ⋙
      schemeRealizationPullback noLaws (fun _ => 1) (𝟙 _) f).map sourceZeroMap ≫
        (forgetLawPullbackComponent f).hom =
      (forgetLawPullbackComponent f).hom ≫
        (schemeRealizationPullback vanishingSectionLaws (fun _ => 1) (𝟙 _) f ⋙
          lawDeclarationRestriction forgetLaw (fun _ => 1) (f ≫ 𝟙 _)).map sourceZeroMap :=
  (lawDeclarationRestrictionPullbackIso forgetLaw (fun _ => 1) (𝟙 _) f).hom.naturality sourceZeroMap

end LawForgettingExamples


namespace SelectedLawForgettingExamples

/-- Two designated sections of one actual rank-one carrier. -/
def signature : Signature where
  SortType := Unit
  Total := Bool
  totalArity _ := ⟨[], ()⟩
  Rel := Empty
  relInputs i := nomatch i
  Partial := Empty
  partialArity i := nomatch i
  Quantity := Empty
  quantityArity i := nomatch i

/-- The actual primary Law equates the two named nullary primitives. -/
def primaryLaw : Law signature :=
  Law.equality (Γ := [])
    (.app (.total (false : signature.Total)) (fun {_} i => nomatch i))
    (.app (.total (true : signature.Total)) (fun {_} i => nomatch i))

/-- A Part I presentation carrying this primary Law under its actual required name. -/
def presentation : PrimitivePresentation where
  signature := signature
  laws := ⟨Unit, fun _ => primaryLaw, fun _ => .required⟩
  derived _ h := by cases h

/-- The ambient context retains the primary Law and all primitive declarations. -/
def largeContext : DeclarationContext presentation := DeclarationContext.full presentation

/-- This context removes only the Law, keeping every primitive declaration. -/
def smallContext : DeclarationContext presentation where
  declarations := {d | d = .sort () ∨ ∃ b, d = .total b}
  closed kept := by
    rcases kept with rfl | ⟨b, rfl⟩
    · rw [Declaration.sort_dependencies]
      exact Set.empty_subset _
    · rw [Declaration.total_dependencies, Declaration.sorts_eq_image]
      rintro _ ⟨s, _, rfl⟩
      cases s
      exact Or.inl rfl

/-- The concrete declaration inclusion used by the realization restriction. -/
theorem inclusion : smallContext ≤ largeContext := fun _ _ => Set.mem_univ _

/-- All actual primitive sort declarations occur on both sides. -/
theorem keeps_sort (s : signature.SortType) :
    Declaration.sort s ∈ smallContext.declarations := by
  cases s
  exact Or.inl rfl

/-- All actual primitive operation declarations occur on both sides. -/
theorem keeps_total (b : signature.Total) :
    Declaration.total b ∈ smallContext.declarations := Or.inr ⟨b, rfl⟩

/-- The large selected presentation retains the actual required primary name. -/
def primaryName : (DeclarationContext.Selected.presentation largeContext).theory.LawName :=
  ⟨⟨(), Set.mem_univ _⟩, rfl⟩

/-- The smaller selected presentation has no required Law names. -/
theorem no_small_required_name
    (i : (DeclarationContext.Selected.presentation smallContext).theory.LawName) : False := by
  rcases i.val.property with h | ⟨b, h⟩ <;> cases h

/-- The two original primitive names type the primary equation in the
actual large selected signature. This is its tensor AST, not a satisfaction certificate. -/
def primaryTensorLaw : TensorLaw ℤ (DeclarationContext.Selected.signature largeContext) where
  source := .arguments []
  target := .sort ⟨(), Set.mem_univ _⟩
  left := .total (⟨false, Set.mem_univ _⟩ :
    (DeclarationContext.Selected.signature largeContext).Total)
  right := .total (⟨true, Set.mem_univ _⟩ :
    (DeclarationContext.Selected.signature largeContext).Total)

/-- The ambient named syntax retains the actual required primary Law. -/
def largeWriting (_ : (DeclarationContext.Selected.presentation largeContext).theory.LawName) :
    WrittenLaw ℤ (DeclarationContext.Selected.signature largeContext) := .inl primaryTensorLaw

/-- Removing the primary name removes its syntax from the retained family. -/
def smallWriting (i : (DeclarationContext.Selected.presentation smallContext).theory.LawName) :
    WrittenLaw ℤ (DeclarationContext.Selected.signature smallContext) :=
  False.elim (no_small_required_name i)

/-- Syntax compatibility for the actual Law-only inclusion is generated
without asking for a semantic Law-preservation conclusion. -/
theorem writing_compatible
    (i : (DeclarationContext.Selected.presentation smallContext).theory.LawName) :
    (smallWriting i).rename (DeclarationContext.Selected.namesOfLE inclusion) =
      largeWriting (selectedRequiredLawOfLE inclusion i) :=
  False.elim (no_small_required_name i)

/-- Both actual nullary primitives are the zero sheaf morphism, on the
nonzero arithmetic rank-one carrier. -/
def sourceStructure : SchemeTensorStructure (Spec (CommRingCat.of ℤ))
    (DeclarationContext.Selected.signature largeContext) where
  carrier _ := unitModule _
  total _ := 0
  quantity i := nomatch i.val

/-- The nonempty primary-Law syntax is satisfied by the concrete structure. -/
theorem source_satisfies :
    SatisfiesSchemeLaws (writtenLawPresentation largeWriting) (𝟙 _) sourceStructure := by
  intro U
  constructor
  · intro i
    have same : primaryTensorLaw = i.val.2 := Sum.inl.inj i.property
    change ((i.val.2).mapScalars (sectionBaseMap (𝟙 _) U.1)).holds _
    rw [← same]
    rfl
  · intro i
    have impossible : Sum.inl primaryTensorLaw = Sum.inr i.val.2 := i.property
    cases impossible

/-- An actual object in the full realization category of the large
selected presentation, with its primary Law still present. -/
def sourceObject : SchemeRealization (writtenLawPresentation largeWriting) (fun _ => 1) (𝟙 _) :=
  ⟨sourceStructure,
    ⟨fun _ => SchemeLawExamples.sectionStructure_rank_one 0 (), source_satisfies⟩⟩

/-- The same actual carrier with unequal designated sections violates the
primary Law: the first section is one and the second is zero. -/
def badStructure : SchemeTensorStructure (Spec (CommRingCat.of ℤ))
    (DeclarationContext.Selected.signature largeContext) where
  carrier _ := unitModule _
  total op := match (op.val : Bool) with
    | false => 𝟙 _
    | true => 0
  quantity i := nomatch i.val

/-- The concrete selected primary Law has a negative instance on the same
rank-one arithmetic carrier, so its nonempty source family is substantive. -/
theorem badStructure_not_satisfies :
    ¬ SatisfiesSchemeLaws (writtenLawPresentation largeWriting) (𝟙 _) badStructure := by
  intro h
  let U : (Spec (CommRingCat.of ℤ)).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have law := h.tensor U ⟨(primaryName, primaryTensorLaw), rfl⟩
  change PiTensorProduct.lift ((sectionsStructure badStructure U.1).total ⟨false, Set.mem_univ _⟩) =
    PiTensorProduct.lift ((sectionsStructure badStructure U.1).total ⟨true, Set.mem_univ _⟩) at law
  have right_zero : (sectionsStructure badStructure U.1).total ⟨true, Set.mem_univ _⟩ = 0 := by
    apply MultilinearMap.ext
    intro x
    rfl
  rw [right_zero, map_zero] at law
  have value := LinearMap.congr_fun law
    (PiTensorProduct.tprod Γ(Spec (CommRingCat.of ℤ), U.1) (fun i => nomatch i.2))
  rw [PiTensorProduct.lift.tprod] at value
  change pureTensorSections badStructure.carrier U.1 [] _ = 0 at value
  rw [pureTensorSections_nil] at value
  have scalar := congrArg (fun x => (Scheme.ΓSpecIso (CommRingCat.of ℤ)).hom x) value
  exact (by decide : (1 : ℤ) ≠ 0) (by simpa only [map_one, map_zero] using scalar)

/-- An actual noninvertible preserving endomorphism of the selected source
object. All nullary operations are zero, so the zero carrier map preserves them. -/
def sourceZeroMap : sourceObject ⟶ sourceObject := ObjectProperty.homMk
  { onSort := fun _ => 0
    preservesTotal := fun _ => by
      simp only [sourceObject, sourceStructure, Limits.comp_zero]
    preservesQuantity := fun i => nomatch i.val }

/-- The ambient presentation has a nonempty tensor Law family. -/
theorem source_law_nonempty : Nonempty (writtenLawPresentation largeWriting).tensorIndex :=
  ⟨⟨(primaryName, primaryTensorLaw), rfl⟩⟩

/-- The target presentation actually has no tensor Law, rather than the
same family under a new primitive signature. -/
theorem target_law_empty : IsEmpty (writtenLawPresentation smallWriting).tensorIndex :=
  ⟨fun i => no_small_required_name i.val.1⟩

/-- Restrict the concrete source object through the actual `U ≤ V`,
which forgets the primary Law while retaining all primitive names. -/
def restrictedObject :=
  (selectedLawDeclarationRestriction inclusion smallWriting largeWriting writing_compatible
    (fun _ => 1) (𝟙 _)).obj sourceObject

/-- The actual retained operation is the same zero sheaf morphism after
the selected Law declaration has been forgotten. -/
theorem restricted_primitive (b : Bool) :
    restrictedObject.obj.total ⟨b, keeps_total b⟩ = 0 := by
  change (𝟙 _ ≫ (0 : unitModule (Spec (CommRingCat.of ℤ)) ⟶ _)) = 0
  exact Category.id_comp _

/-- The actual selected restriction retains the concrete source carrier map. -/
theorem restricted_map (s : (DeclarationContext.Selected.signature smallContext).SortType) :
    ((selectedLawDeclarationRestriction inclusion smallWriting largeWriting writing_compatible
      (fun _ => 1) (𝟙 _)).map sourceZeroMap).hom.onSort s = 0 := rfl

/-- Apply the coefficient-pullback natural isomorphism to the concrete
source object of the actual selected presentation. -/
def pullbackComponent {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of ℤ)) :=
  (selectedLawDeclarationRestrictionPullbackIso inclusion smallWriting largeWriting writing_compatible
    (fun _ => 1) (𝟙 _) f).app sourceObject

/-- The selected coefficient comparison commutes with the actual noninvertible
source endomorphism, retaining the full realization category's maps. -/
theorem pullback_naturality {Y : Scheme} (f : Y ⟶ Spec (CommRingCat.of ℤ)) :
    ((selectedLawDeclarationRestriction inclusion smallWriting largeWriting writing_compatible
      (fun _ => 1) (𝟙 _)) ⋙ schemeRealizationPullback (writtenLawPresentation smallWriting)
        (fun _ => 1) (𝟙 _) f).map sourceZeroMap ≫ (pullbackComponent f).hom =
      (pullbackComponent f).hom ≫
        (schemeRealizationPullback (writtenLawPresentation largeWriting) (fun _ => 1) (𝟙 _) f ⋙
          selectedLawDeclarationRestriction inclusion smallWriting largeWriting writing_compatible
            (fun _ => 1) (f ≫ 𝟙 _)).map sourceZeroMap :=
  (selectedLawDeclarationRestrictionPullbackIso inclusion smallWriting largeWriting writing_compatible
    (fun _ => 1) (𝟙 _) f).hom.naturality sourceZeroMap

end SelectedLawForgettingExamples

end
end SHIGURE.RealizationFamilies
