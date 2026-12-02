import Formal.SHIGURE.Part3.SemanticChanges.CarrierActionExamples
import Formal.SHIGURE.Part3.SemanticChanges.ComparisonPredicateExamples
import Formal.SHIGURE.Part3.SemanticChanges.FixedRelationRepresentativeExample

/-!
# Counterexamples for the ambient conditions on fixed data

The integer and zero modules separate equality of carriers from the existence
of a specified sort. On a single three-state permutation carrier, equality of
carriers holds while a simultaneous transposition at both sorts moves the
shared component. In set semantics, interpreting a fixed unary relation by
truth changes its empty interpretation on a singleton carrier.
-/

open CategoryTheory

namespace SHIGURE.SemanticChanges.AmbientPredicateExamples

noncomputable section

open RealizationExamples ComparisonPredicateExamples CarrierActionExamples

/-- Send the sole name of the ledger's declaration-free scalar vocabulary to a chosen sort. -/
private def oneName (S : Signature) (s : S.SortType) : SignatureNames (Ledger.nativeScalarSignature ℚ) S where
  onSort _ := s
  onTotal x := nomatch x
  onRel x := nomatch x
  onPartial x := nomatch x
  onQuantity x := nomatch x
  totalArity x := nomatch x
  relInputs x := nomatch x
  partialArity x := nomatch x
  quantityArity x := nomatch x

/-- The two endpoints share exactly the chosen sort and no primitive operations. -/
def oneShared (S : Signature) (s : S.SortType) : SharedSignature S S :=
  ⟨Ledger.nativeScalarSignature ℚ, oneName S s, oneName S s⟩

/-- The unique scalar name embeds, as do the four empty primitive name sets. -/
theorem oneShared_closed (S : Signature) (s : S.SortType) : (oneShared S s).IsSubsignature := by
  have inclusion : (oneName S s).IsInclusion := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨⟩ ⟨⟩ _
      rfl
    all_goals intro x; exact nomatch x
  exact ⟨inclusion, inclusion⟩

/-- The selected sort occurs in the fixed vocabulary at both endpoints. -/
private theorem oneShared_mem (S : Signature) (s : S.SortType) :
    s ∈ Set.range (oneShared S s).left.onSort := ⟨Ledger.NativeScalarSort.scalar, rfl⟩

/-- Both designated values in the zero submodule are its unique element. -/
abbrev zeroEndpoint : pointedRule.Category :=
  pointedStructure (ModuleCat.of ℤ (⊥ : Submodule ℤ ℤ)) (fun _ => 0)

/-- The zero submodule has one element while the integer module distinguishes zero and one. -/
private theorem different_carriers :
    pointedRule.carrier pointedEndpoint () ≠ pointedRule.carrier zeroEndpoint () := by
  intro e
  have same := congrArg (fun M : ModuleCat ℤ => Subsingleton M) e
  have h : Subsingleton (⊥ : Submodule ℤ ℤ) := Submodule.subsingleton_iff_eq_bot.mpr rfl
  have hh : Subsingleton ℤ := same.mpr h
  exact Int.zero_ne_one (hh.allEq 0 1)

/-- Sharing the module sort forces incompatible integer and zero carriers to agree. -/
theorem not_fixedCarrierAgreement :
    ¬ FixedCarrierAgreement pointedRule (𝟭 _) (oneShared pointedSignature ()) :=
  fun h => different_carriers (h pointedEndpoint zeroEndpoint () (oneShared_mem _ _))

/-- A genuine constant functor pulls every marked module back to the zero module. -/
abbrev zeroPullback : pointedRule.Category ⥤ pointedRule.Category :=
  (Functor.const pointedRule.Category).obj zeroEndpoint

/-- Replacing identity restriction by the constant zero functor changes the integer carrier. -/
theorem not_pullbackCarrierIdentification :
    ¬ PullbackCarrierIdentification pointedRule pointedRule zeroPullback id :=
  fun h => different_carriers (h pointedEndpoint ()).symm

/-- Sharing the module sort also fails for the independent reindexed endpoint carriers. -/
theorem not_reindexedFixedAgreement :
    ¬ ReindexedFixedAgreement pointedRule pointedRule id (oneShared pointedSignature ()) :=
  fun h => different_carriers (h pointedEndpoint zeroEndpoint () (oneShared_mem _ _))

/-- The same marked modules meet both shared agreements with the empty shared
signature, and identity restriction preserves the actual carrier of every module. -/
theorem pointed_carrier_conditions :
    FixedCarrierAgreement pointedRule (𝟭 _) pointedShared ∧
    ReindexedFixedAgreement pointedRule pointedRule id pointedShared ∧
    PullbackCarrierIdentification pointedRule pointedRule (𝟭 _) id := by
  refine ⟨pointed_fixed_agreement, ?_, pointed_carrier_identification⟩
  rintro A B s ⟨name, _⟩
  exact Empty.elim name

/-- The shared name designates the first of the two sorts of the binary permutation rule. -/
abbrev permutationShared := oneShared ((permutationRules id).signature 0) false

/-- The Part II binary operation lives on the unique rule object. -/
abbrev permutationEndpoint : permutationRule.Category := ()

/-- Acting on both sorts by the same transposition preserves the binary operation. -/
def simultaneousSwap : permutationEndpoint ⟶ permutationEndpoint :=
  ⟨fun _ => Equiv.swap (0 : Fin 3) 1,
    { total := fun _ => rfl
      relation := fun r => nomatch r
      partialOp := fun p => nomatch p
      quantity := fun q => nomatch q }⟩

/-- At the shared sort the permitted transposition sends zero to one. -/
private theorem swap_moves : simultaneousSwap.val false ≠ Equiv.refl (Fin 3) := by
  intro h
  have atZero := congrArg (fun e : Equiv.Perm (Fin 3) => e 0) h
  change Equiv.swap (0 : Fin 3) 1 0 = 0 at atZero
  rw [Equiv.swap_apply_left] at atZero
  exact (by decide : (1 : Fin 3) ≠ 0) atZero

/-- Every endpoint has the same permutation carrier at its shared sort. -/
theorem permutation_fixed : FixedCarrierAgreement permutationRule (𝟭 _) permutationShared :=
  fun _ _ _ _ => rfl

/-- The actual identity restriction identifies each permutation carrier with itself. -/
theorem permutation_carrier : PullbackCarrierIdentification permutationRule permutationRule (𝟭 _) id :=
  fun _ _ => rfl

/-- Reindexing a shared name by the identity retains the unique permutation carrier. -/
theorem permutation_reindexed_fixed : ReindexedFixedAgreement permutationRule permutationRule id permutationShared :=
  fun _ _ _ _ => rfl

/-- The endpoint condition fails because one genuine, operation-preserving arrow moves the shared sort. -/
theorem not_endpointMapsFixShared : ¬ EndpointMapsFixShared permutationRule permutationShared := by
  intro h
  obtain ⟨_, e⟩ := h simultaneousSwap false (oneShared_mem _ _)
  exact swap_moves e

/-- The transposition fails the ordinary fixed-component condition at the same endpoints. -/
theorem not_fixesShared :
    ¬ FixesShared permutationRule (𝟭 _) permutationShared permutation_fixed simultaneousSwap :=
  fun h => swap_moves (h false (oneShared_mem _ _))

/-- Identity reindexing also detects the movement of the common name by the transposition. -/
theorem not_fixesReindexedShared :
    ¬ FixesReindexedShared permutationRule permutationRule (𝟭 _) id permutationShared
      permutation_carrier permutation_reindexed_fixed simultaneousSwap :=
  fun h => swap_moves (h false (oneShared_mem _ _))

/-- All arrows fix the original empty shared vocabulary. With the first sort
shared, the identity arrow at the same endpoint satisfies both fixed conditions. -/
theorem permutation_fixed_conditions :
    EndpointMapsFixShared permutationRule ((permutationRules id).shared 0 0) ∧
    FixesShared permutationRule (𝟭 _) permutationShared permutation_fixed (𝟙 permutationEndpoint) ∧
    FixesReindexedShared permutationRule permutationRule (𝟭 _) id permutationShared
      permutation_carrier permutation_reindexed_fixed (𝟙 permutationEndpoint) := by
  refine ⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩
  rintro A B h s ⟨name, _⟩
  exact Empty.elim name

open FixedRelationRepresentativeExample

/-- Use the full fixed vocabulary of the Part III unary-relation presentation. -/
abbrev relationShared := family.sharedNames (Discrete.mk ()) (Discrete.mk ())

/-- Both named inclusions are the identity on the unary vocabulary. -/
theorem relation_closed : relationShared.IsSubsignature := family.sharedNames_closed _ _

/-- The original unary relation is empty on its inhabited singleton carrier. -/
def emptyRelation : Structure FixedRelationRepresentativeExample.signature where
  carrier _ := Unit
  total n := nomatch n
  relation _ := ∅
  partialDomain p := nomatch p
  partialValue p := nomatch p
  quantity n := nomatch n

/-- The fixed data come directly from the model's reduct along the named inclusion. -/
abbrev relationData := relationShared.right.restrict emptyRelation

/-- With no required Laws, the structure with empty relation is an admitted fixed endpoint. -/
def relationEndpoint : FixedTarget (P := presentation.theory) (Q := presentation.theory)
    (closed := relation_closed) (data := relationData) relationShared where
  model := ⟨emptyRelation, fun l => nomatch l.val⟩
  fixed := rfl

/-- The alternative interpretation sends the unary relation to truth and preserves the sort. -/
def relationToTruth : Interpretation presentation.theory presentation.theory where
  onSort := id
  translation :=
    { Translation.identity FixedRelationRepresentativeExample.signature with relation := fun _ => .truth }
  total n := nomatch n
  quantity n := nomatch n
  partialDefined n := nomatch n
  definedPartial n := nomatch n
  preserves n := nomatch n.val

/-- The identity interpretation preserves these fixed data at every admitted target. -/
theorem identity_preservesFixedData :
    PreservesFixedData (closed := relation_closed) (data := relationData) relationShared
      (Interpretation.identity presentation.theory) := by
  intro B
  have e := Functor.congr_obj (Interpretation.pullback_identity presentation.theory) B.model
  exact (congrArg (fun M : Model presentation.theory => relationShared.left.restrict M.obj) e).trans B.fixed

/-- The pullback along the replacement by truth has a satisfying unary tuple
in the singleton target, whereas its prescribed empty relation has none. -/
theorem not_preservesFixedData :
    ¬ PreservesFixedData (closed := relation_closed) (data := relationData) relationShared relationToTruth := by
  intro h
  let pulled := relationShared.left.restrict (relationToTruth.pullbackModel relationEndpoint.model).obj
  have found : (pulled.relation ()).Nonempty := ⟨.cons () .empty, True.intro⟩
  have same := congrArg (fun X : Structure FixedRelationRepresentativeExample.signature => (X.relation ()).Nonempty) (h relationEndpoint)
  obtain ⟨_, impossible⟩ := same.mp found
  exact impossible

end

end SHIGURE.SemanticChanges.AmbientPredicateExamples
