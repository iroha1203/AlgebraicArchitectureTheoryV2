import Formal.SHIGURE.Part3.SemanticChanges.ComparisonPresentation

/-!
# Comparison symbols on the actual target carriers

Construction 7.5's symbol `H_s : s₀ → u(s)₁` is interpreted between the
independent source and target models. Setting 7.1 identifies the target
carrier with the carrier of the actual theory pullback. This module makes
that identification explicit before applying primitive preservation.

## Implementation notes

The target signature and its carrier rule appear in every comparison-map
type. They are not phantom labels on the pulled-back source rule. Fixed
components are reconstructed from the shared reduct, while arbitrary
variable components are transported through the specified carrier equality.
-/

open CategoryTheory

universe u v w t₀ t₁ h₀ h₁ d₀ d₁

namespace SHIGURE.SemanticChanges

variable {S T : Signature.{u}} {C : Cat.{v,w}} {O₀ : Type t₀} {O₁ : Type t₁}
variable (r₀ : StructureRule.{u,v,w,t₀,h₀,d₀} S C O₀)
variable (r₁ : StructureRule.{u,v,w,t₁,h₁,d₁} T C O₁)
variable (P : r₁.Category ⥤ r₀.Category) (onSort : S.SortType → T.SortType)
variable (shared : SharedSignature S T)

/-- Setting 7.1's specified carrier identification for the actual theory
pullback, independent of every candidate comparison map. -/
def PullbackCarrierIdentification : Prop :=
  ∀ (B : r₁.Category) (s : S.SortType), r₀.carrier (P.obj B) s = r₁.carrier B (onSort s)

/-- Independent admitted endpoints share exactly their fixed reduct carriers. -/
def ReindexedFixedAgreement : Prop :=
  ∀ (A : r₀.Category) (B : r₁.Category) (s : S.SortType),
    s ∈ Set.range shared.left.onSort → r₀.carrier A s = r₁.carrier B (onSort s)

/-- Actual mixed interpretations of the newly added variable-map symbols. -/
structure ReindexedSymbolData where
  /-- The independent lawful admitted source model. -/
  source : r₀.Category
  /-- The independent lawful admitted target model. -/
  target : r₁.Category
  /-- Interpret the actual symbol of arity `s₀ → u(s)₁`, with no requirement
that this map be a term or split on the endpoint trivializing cover. -/
  value (s : shared.VariableSort) : r₀.carrier source s.val ⟶ r₁.carrier target (onSort s.val)

/-- The new symbol interpreted by a reindexed map has exactly the declared
source and target sorts of the actual comparison signature. -/
theorem reindexed_symbol_arity (s : shared.VariableSort) :
    (shared.comparisonSignature onSort).totalArity (comparisonSymbol shared onSort s) =
      ⟨[shared.leftSort s.val], shared.rightSort (onSort s.val)⟩ := rfl

/-- Reconstruct every component, including the prescribed fixed identity,
then identify the actual target carrier with the pullback carrier. -/
noncomputable def reindexedCarrierMap
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    (x : ReindexedSymbolData r₀ r₁ onSort shared) (s : S.SortType) :
    r₀.carrier x.source s ⟶ r₀.carrier (P.obj x.target) s := by
  classical
  exact if hs : s ∈ Set.range shared.left.onSort then
      eqToHom ((fixed x.source x.target s hs).trans (carrierEq x.target s).symm)
    else x.value ⟨s, hs⟩ ≫ eqToHom (carrierEq x.target s).symm

/-- Fixed components of the reindexed comparison are the prescribed
identity transports of Setting 7.1. -/
theorem reindexedCarrierMap_fixed
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    (x : ReindexedSymbolData r₀ r₁ onSort shared) (s : S.SortType)
    (hs : s ∈ Set.range shared.left.onSort) :
    reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed x s =
      eqToHom ((fixed x.source x.target s hs).trans (carrierEq x.target s).symm) := by
  simp only [reindexedCarrierMap, dif_pos hs]

/-- Variable components evaluate the actual declared symbols, followed by
Setting 7.1's identification with the pullback carrier. -/
theorem reindexedCarrierMap_variable
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    (x : ReindexedSymbolData r₀ r₁ onSort shared) (s : shared.VariableSort) :
    reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed x s.val =
      x.value s ≫ eqToHom (carrierEq x.target s.val).symm := by
  simp only [reindexedCarrierMap, dif_neg s.property]

/-- All primitive preservation equations evaluated on the reconstructed
carrier family. The pullback primitives are the translated evaluations
specified and verified by the realization mode in Setting 7.1. -/
def ReindexedComparisonEquations
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    (x : ReindexedSymbolData r₀ r₁ onSort shared) : Prop :=
  r₀.Preserves (reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed x)

/-- Construction 7.5's actual target-carrier mixed interpretation. -/
abbrev ReindexedMixedInterpretation
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared) :=
  {x : ReindexedSymbolData r₀ r₁ onSort shared //
    ReindexedComparisonEquations r₀ r₁ P onSort shared carrierEq fixed x}

/-- Evaluate the declared symbols into the primitive comparison API. -/
noncomputable def readReindexedMixed
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    (x : ReindexedMixedInterpretation r₀ r₁ P onSort shared carrierEq fixed) : MixedInterpretation r₀ P :=
  ⟨⟨x.val.source, x.val.target,
    reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed x.val⟩, x.property⟩

/-- The semantic maps whose shared components are exactly the prescribed
identity after the actual pullback-carrier identification. -/
def FixesReindexedShared
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    {A : r₀.Category} {B : r₁.Category} (h : A ⟶ P.obj B) : Prop :=
  ∀ (s : S.SortType) (hs : s ∈ Set.range shared.left.onSort),
    h.val s = eqToHom ((fixed A B s hs).trans (carrierEq B s).symm)

/-- Reconstructing every variable symbol from a semantic arrow returns
all its components; fixed components use the endpoint identity condition. -/
theorem reindexedCarrierMap_ofHom
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    {A : r₀.Category} {B : r₁.Category} (h : A ⟶ P.obj B)
    (fixes : FixesReindexedShared r₀ r₁ P onSort shared carrierEq fixed h) :
    reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed
      ⟨A, B, fun s => h.val s.val ≫ eqToHom (carrierEq B s.val)⟩ = h.val := by
  funext s
  by_cases hs : s ∈ Set.range shared.left.onSort
  · exact (reindexedCarrierMap_fixed r₀ r₁ P onSort shared carrierEq fixed _ s hs).trans
      (fixes s hs).symm
  · rw [reindexedCarrierMap_variable r₀ r₁ P onSort shared carrierEq fixed _ ⟨s, hs⟩]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- Theorem 7.6: strict-endpoint recovery from the actual declared variable
maps into `u(s)₁`, including every fixed component and every noninvertible map. -/
noncomputable def reindexedStrictFiberEquiv
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    (A : r₀.Category) (B : r₁.Category) :
    {H : ∀ s : shared.VariableSort, r₀.carrier A s.val ⟶ r₁.carrier B (onSort s.val) //
      ReindexedComparisonEquations r₀ r₁ P onSort shared carrierEq fixed ⟨A,B,H⟩} ≃
      {h : A ⟶ P.obj B // FixesReindexedShared r₀ r₁ P onSort shared carrierEq fixed h} where
  toFun H := ⟨⟨reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed ⟨A,B,H.val⟩,
    H.property⟩, reindexedCarrierMap_fixed r₀ r₁ P onSort shared carrierEq fixed _⟩
  invFun h := ⟨fun s => h.val.val s.val ≫ eqToHom (carrierEq B s.val), by
    change r₀.Preserves (reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed _)
    rw [reindexedCarrierMap_ofHom r₀ r₁ P onSort shared carrierEq fixed h.val h.property]
    exact h.val.property⟩
  left_inv H := by
    apply Subtype.ext
    funext s
    change reindexedCarrierMap r₀ r₁ P onSort shared carrierEq fixed ⟨A, B, H.val⟩ s.val ≫
      eqToHom (carrierEq B s.val) = H.val s
    rw [reindexedCarrierMap_variable r₀ r₁ P onSort shared carrierEq fixed _ s]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  right_inv h := Subtype.ext (Subtype.ext
    (reindexedCarrierMap_ofHom r₀ r₁ P onSort shared carrierEq fixed h.val h.property))

/-- All endpoint comparison squares between the actual interpreted symbols. -/
abbrev ReindexedComparisonGroupoid
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared) :=
  InducedCategory (Core (Comma (𝟭 r₀.Category) P))
    (fun x : ReindexedMixedInterpretation r₀ r₁ P onSort shared carrierEq fixed =>
      (⟨mixedComma r₀ P (readReindexedMixed r₀ r₁ P onSort shared carrierEq fixed x)⟩ : Core _))

/-- The actual primitive evaluation functor, with source and target rules. -/
noncomputable def reindexedReadout
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared) :
    ReindexedComparisonGroupoid r₀ r₁ P onSort shared carrierEq fixed ⥤
      Core (Comma (𝟭 r₀.Category) P) := inducedFunctor _

/-- The primitive readout recovers every object and comparison square for
arbitrary shared signatures with Setting 7.1's carrier and fixed-map data.
This API lemma supplies Theorem 7.6 on the closed comparison fibers. -/
theorem reindexedReadout_isEquivalence
    (carrierEq : PullbackCarrierIdentification r₀ r₁ P onSort)
    (fixed : ReindexedFixedAgreement r₀ r₁ onSort shared)
    (fixedMaps : EndpointMapsFixShared r₀ shared) :
    (reindexedReadout r₀ r₁ P onSort shared carrierEq fixed).IsEquivalence := by
  let R := reindexedReadout r₀ r₁ P onSort shared carrierEq fixed
  refine { faithful := (fullyFaithfulInducedFunctor _).faithful,
           full := (fullyFaithfulInducedFunctor _).full, essSurj := R.essSurj_of_surj ?_ }
  rintro ⟨⟨A, B, h⟩⟩
  have fixes : FixesReindexedShared r₀ r₁ P onSort shared carrierEq fixed h := by
    intro s hs
    obtain ⟨_, he⟩ := fixedMaps h s hs
    exact he
  let e := reindexedStrictFiberEquiv r₀ r₁ P onSort shared carrierEq fixed A B
  let H := e.symm ⟨h, fixes⟩
  refine ⟨⟨⟨A, B, H.val⟩, H.property⟩, ?_⟩
  exact congrArg (fun g : {h : A ⟶ P.obj B //
    FixesReindexedShared r₀ r₁ P onSort shared carrierEq fixed h} =>
      (⟨⟨A, B, g.val⟩⟩ : Core (Comma (𝟭 r₀.Category) P))) (e.apply_symm_apply ⟨h, fixes⟩)

end SHIGURE.SemanticChanges
