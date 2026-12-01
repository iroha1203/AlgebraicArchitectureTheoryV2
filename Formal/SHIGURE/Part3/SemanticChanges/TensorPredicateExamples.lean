import Formal.SHIGURE.Part3.SemanticChanges.SpecifiedTensorContextExample

/-! # Examples for the admissibility conditions on tensor interpretations

## Implementation notes

Two required Law names state the same equation over the rational numbers.
Keeping one name tests the particular tree chosen for a representative, a unit
or a compositor. The existing unary model supplies distinct named partial maps.
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.PredicateExamples

/-- Two sorts and one nullary operation allow a sort translation to identify
the sorts while preserving the operation's output type. -/
def signature : Signature where
  SortType := Bool
  Total := Unit
  Rel := Empty
  Partial := Empty
  Quantity := Empty
  totalArity _ := ⟨[], false⟩
  relInputs := Empty.elim
  partialArity := Empty.elim
  quantityArity := Empty.elim

/-- The equation of the unique constant with itself is the common statement
of two different required Law names. -/
def constantLaw : TensorLaw ℚ signature :=
  equation (.total ()) (.total ())

/-- The two Boolean Law names label exactly the same written equation. -/
def theory : Presentation ℚ where
  signature := signature
  fullDomain := ⟨inferInstanceAs (IsEmpty Empty), inferInstanceAs (IsEmpty Empty)⟩
  LawName := Bool
  law _ := constantLaw

/-- Both Boolean sorts carry the rational line, and the nullary operation picks one.
The two named Laws hold because both sides denote that very operation. -/
def rationalModel : Models theory ℚ where
  obj := {
    carrier := fun _ => ModuleCat.of ℚ ℚ
    total _ := {
      toFun := fun _ => 1
      map_update_add' _ i _ _ := nomatch i.2
      map_update_smul' _ i _ _ := nomatch i.2 }
    quantity q := nomatch q }
  property _ := rfl

/-- The actual nullary operation distinguishes the designated value from zero
in the model used for the named Law and comparison examples. -/
theorem rationalModel_designates_one :
    rationalModel.obj.designated () rfl = (1 : ℚ) ∧
      rationalModel.obj.designated () rfl ≠ (0 : ℚ) :=
  ⟨rfl, (one_ne_zero : (1 : ℚ) ≠ 0)⟩

/-- This context retains both sorts and the constant, and precisely one required Law. -/
def keep (name : Bool) : Context theory where
  selected := {theory with LawName := Unit, law := fun _ => constantLaw}
  names := ⟨SignatureNames.identity _, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩
  lawName _ := name
  injectiveLaw := fun _ _ _ => Subsingleton.elim _ _
  law_eq _ := rfl

/-- A named leaf has support in the context retaining its own Law. -/
private theorem required_supported (name : Bool) :
    (ProofTree.required name : ProofTree theory).support ⊆ (keep name).kept := by
  intro d hd
  cases d with
  | sort s => exact ⟨s, rfl⟩
  | total f => exact ⟨f, rfl⟩
  | quantity q => exact nomatch q
  | law l => exact ⟨(), ((required_law_mem_iff name l).mp hd).symm⟩

/-- Removing the name of a leaf excludes its tree even if the remaining Law
has exactly the same input and output programs. -/
private theorem other_required_unsupported :
    ¬ (ProofTree.required true : ProofTree theory).support ⊆ (keep false).kept := by
  intro h
  obtain ⟨_, heq⟩ := h ((required_law_mem_iff (P := theory) true true).mpr rfl)
  exact Bool.noConfusion heq

/-- Use the indicated required leaf in every Law proof of the identity program. -/
def representative (name : Bool) : Interpretation theory theory where
  onSort := id
  total f := .total f
  quantity q := nomatch q
  lawProof _ := ⟨.required name, Valid.required (P := theory) name⟩

/-- This different sort map still sends the constant to a well-typed constant. -/
def collapse : Interpretation theory theory where
  onSort _ := false
  total f := .total f
  quantity q := nomatch q
  lawProof _ := ⟨.required false, Valid.required (P := theory) false⟩

/-- Compare the identity programs using the specifically named required leaf. -/
def unitComparison (name : Bool) :
    ComparisonWitness (representative false) (Interpretation.identity theory) where
  sorts := rfl
  total f := by cases f; exact ⟨.required name, Valid.required (P := theory) name⟩
  quantity q := nomatch q

/-- The constant remains the same typed primitive after composing two representatives.
The compositor names its particular Law independently of the representative. -/
def compositeComparison (name : Bool) :
    ComparisonWitness (representative false) ((representative false).comp (representative false)) where
  sorts := rfl
  total f := by cases f; exact ⟨.required name, Valid.required (P := theory) name⟩
  quantity q := nomatch q

/-- The identity routes its one port to itself. The zero operator has no structural routing. -/
theorem wiring_accepts_identity_rejects_zero :
    let e : TensorExpression ℚ signature (.sort false) (.sort false) := .id _
    SameWiring e e ∧ ¬ SameWiring e (.zero _ _) := by
  dsimp only
  refine ⟨⟨_, rfl, rfl⟩, ?_⟩
  rintro ⟨w, _, h⟩
  cases h

/-- A structural wiring inference checks at its own tag. The transitivity
tag cannot justify a structural leaf, even when its equation is true. -/
theorem structural_equation_accepts_wiring_rejects_trans :
    let e : TensorExpression ℚ signature (.sort false) (.sort false) := .id _
    StructuralEquation ℚ signature .wiring (equation e e) ∧
      ¬ StructuralEquation ℚ signature .trans (equation e e) := by
  dsimp only
  exact ⟨.wiring _ _ ⟨_, rfl, rfl⟩, fun h => nomatch h⟩

/-- The reflexivity leaf checks, while a unary node carrying a reflexivity tag
cannot check the very same equation. -/
theorem valid_accepts_leaf_rejects_unary_refl :
    Valid theory (.leaf .refl constantLaw) constantLaw ∧
      ¬ Valid theory (.unary .refl constantLaw (.required false)) constantLaw :=
  ⟨Valid.refl (P := theory) constantLaw.left, fun h => nomatch h⟩

/-- The selected proof trees compare the same programs. A translation moving
the second sort to the first cannot be equivalent to the identity program. -/
theorem equivalent_accepts_identity_rejects_collapse :
    (representative false).Equivalent (Interpretation.identity theory) ∧
      ¬ (representative false).Equivalent collapse := by
  refine ⟨⟨unitComparison false⟩, ?_⟩
  rintro ⟨w⟩
  exact Bool.noConfusion (show true = false from congrFun w.sorts true)

/-- The chosen primitive and required leaf both lie in the retained vocabulary. -/
private theorem representative_supported :
    Supported (representative false) (keep false) (keep false) where
  sorts s := ⟨s, rfl⟩
  total f := by
    cases f
    intro d hd
    apply required_supported false
    exact Or.inr (Or.inl hd)
  quantity q := nomatch q
  laws _ := required_supported false

/-- Changing just the chosen Law proof can destroy support of a representative. -/
theorem supported_detects_chosen_law :
    Supported (representative false) (keep false) (keep false) ∧
      ¬ Supported (representative true) (keep false) (keep false) :=
  ⟨representative_supported, fun h => other_required_unsupported (h.laws ())⟩

/-- The unit comparison on the sole constant retains the chosen Law leaf. -/
private theorem unit_supported :
    ComparisonSupported (unitComparison false) (keep false) (keep false) where
  total f := by cases f; exact required_supported false
  quantity q := nomatch q

/-- The compositor on the sole constant retains the chosen Law leaf. -/
private theorem composite_supported :
    ComparisonSupported (compositeComparison false) (keep false) (keep false) where
  total f := by cases f; exact required_supported false
  quantity q := nomatch q

/-- Comparison support distinguishes two derivations of the same primitive equation. -/
theorem comparison_supported_detects_chosen_law :
    ComparisonSupported (unitComparison false) (keep false) (keep false) ∧
      ¬ ComparisonSupported (unitComparison true) (keep false) (keep false) :=
  ⟨unit_supported, fun h => other_required_unsupported (h.total ())⟩

/-- A one-object theory index with independently chosen unit and composition trees. -/
def choices (unitLaw compLaw : Bool) : ChosenInterpretations ℚ (Discrete Unit) where
  presentation _ := theory
  rep _ := representative false
  unit _ := unitComparison unitLaw
  composition _ _ := compositeComparison compLaw

/-- A closed family retains both comparisons. Changing only the unit leaf or
only the composition leaf violates closure while every representative is supported. -/
theorem closed_detects_unit_and_composition :
    (choices false false).Closed (fun _ => keep false) ∧
      ¬ (choices true false).Closed (fun _ => keep false) ∧
        ¬ (choices false true).Closed (fun _ => keep false) := by
  let j : Discrete Unit := ⟨()⟩
  refine ⟨⟨fun _ => representative_supported, fun _ => unit_supported,
    fun _ _ => composite_supported⟩, ?_, ?_⟩
  · exact fun h => other_required_unsupported ((h.unit j).total ())
  · exact fun h => other_required_unsupported ((h.composition (𝟙 j) (𝟙 j)).total ())

open Specified.UnaryContextExample in
/-- The identity on the rational unary model preserves a context retaining p.
Changing only the target to the context retaining q violates partial-name support. -/
theorem specified_supported_detects_partial_name :
    Specified.Supported (Specified.Interpretation.id Specified.UnaryContextExample.theory)
      (Specified.UnaryContextExample.keep .p) (Specified.UnaryContextExample.keep .p) ∧
      ¬ Specified.Supported (Specified.Interpretation.id Specified.UnaryContextExample.theory)
        (Specified.UnaryContextExample.keep .p) (Specified.UnaryContextExample.keep .q) := by
  constructor
  · exact {
      programs := {
        sorts := fun s => ⟨s, rfl⟩
        total := fun f => nomatch f
        quantity := fun q => nomatch q
        laws := fun l => nomatch l }
      relationNames := fun r => r.property
      partialNames := fun p => p.property }
  · intro h
    exact same_total_context_distinct_partial_values.2.2.1 (h.partialNames ⟨.p, rfl⟩)

end SHIGURE.SemanticChanges.TensorTheory.PredicateExamples
