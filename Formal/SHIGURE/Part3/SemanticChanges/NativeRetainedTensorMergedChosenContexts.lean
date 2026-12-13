import Formal.SHIGURE.Part3.SemanticChanges.NativeRetainedTensorMergedObservationExample
import Formal.SHIGURE.Part3.SemanticChanges.NativeFixedRetainedTotalConsumers

/-! # The original source theory and its proper retained read at one index -/

noncomputable section

namespace SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed

open CategoryTheory TensorRealization

/-- The original source presentation is the only chosen theory index. -/
abbrev Index := Discrete Unit

/-- The sole index of the original source presentation. -/
def point : Index := ⟨()⟩

/-- For equal tensor substitutions, choose reflexive derivations for the unit and composition
witnesses required by Setup 7.1. -/
private def identityComparison {P Q : Presentation ℚ} (i j : Interpretation P Q)
    (same : i.toSubstitution = j.toSubstitution) : ComparisonWitness i j := by
  rcases i with ⟨si, hi⟩
  rcases j with ⟨sj, hj⟩
  dsimp only at same
  cases same
  exact ⟨rfl, fun f => ⟨.leaf .refl (equation _ _), .refl _⟩,
    fun q => ⟨.leaf .refl (equation _ _), .refl _⟩⟩

/-- Reduce support of the reflexive comparison in Setup 7.1 to support of the original
interpretation when the two substitutions agree. -/
private theorem identityComparison_supported {P Q : Presentation ℚ} (i j : Interpretation P Q)
    (same : i.toSubstitution = j.toSubstitution) {U : Context P} {V : Context Q}
    (support : Supported i U V) : ComparisonSupported (identityComparison i j same) U V := by
  rcases i with ⟨si, hi⟩
  rcases j with ⟨sj, hj⟩
  dsimp only at same
  cases same
  constructor
  · intro f
    simpa only [identityComparison, ProofTree.support, lawSupport, equation, Set.union_self] using support.total f
  · intro q
    simpa only [identityComparison, ProofTree.support, lawSupport, equation, Set.union_self] using support.quantity q

/-- Use the source theory's identity as the representative of every arrow of the singleton index in
Setup 7.1. -/
private abbrev identityProgram := Interpretation.identity theory

/-- Compute the identity substitution twice on the source reads to supply the composition witness in
Setup 7.1. -/
private theorem identityComposite :
    (identityProgram.comp identityProgram).toSubstitution = identityProgram.toSubstitution := by
  apply subst_ext_pointwise (i := (identityProgram.comp identityProgram).toSubstitution)
    (j := identityProgram.toSubstitution) rfl
  · intro f
    exact comp_names_inner_total identityProgram.toSubstitution (SignatureNames.identity theory.signature) f
  · intro q
    exact nomatch q

/-- The only theory representative is the identity of the actual source presentation. -/
def choices : ChosenInterpretations ℚ Index where
  presentation _ := theory
  rep _ := identityProgram
  unit _ := identityComparison identityProgram identityProgram rfl
  composition _ _ := identityComparison identityProgram (identityProgram.comp identityProgram)
    identityComposite.symm

/-- There are no additional identifications imposed on the singleton theory index. -/
def identifications : ChosenIdentifications.{0,0,0,0} choices where
  Index := Empty
  source := Empty.elim
  target := Empty.elim
  left a := nomatch a
  right a := nomatch a
  witness a := nomatch a

/-- The full source presentation, including both original read names. -/
def fullContext : Context theory where
  selected := theory
  names := ⟨SignatureNames.identity theory.signature, Function.injective_id, Function.injective_id,
    Function.injective_id, Function.injective_id, Function.injective_id⟩
  lawName := id
  injectiveLaw := Function.injective_id
  law_eq l := nomatch l

/-- Use the identity names to place every source declaration in the full context, establishing the
upper inclusion in Setup 7.1. -/
private theorem full_keeps (d : Declaration theory) : d ∈ fullContext.kept := by
  cases d with
  | sort s => exact ⟨s, rfl⟩
  | total f => exact ⟨f, rfl⟩
  | quantity q => exact nomatch q
  | law l => exact nomatch l

/-- Deduce support of the identity representative from retention of every declaration in the upper
context of Setup 7.1. -/
private theorem supportFull : Supported identityProgram fullContext fullContext where
  sorts _ := full_keeps _
  total _ _ _ := full_keeps _
  quantity q := nomatch q
  laws l := nomatch l

/-- Select the source read indexed by true for the smaller context in the restriction example of
Setup 7.1. -/
private abbrev selectedContext := OneReadContext.context theory true

/-- Verify that the identity translation stays within the selected read context so it defines the
lower family in Setup 7.1. -/
private theorem supportSelected : Supported identityProgram selectedContext selectedContext :=
  OneReadContext.supported identityProgram (SignatureNames.identity theory.signature) rfl true

/-- Extend support of the identity on a single context to the constant family of Setup 7.1 using
reflexive unit and composition trees. -/
private def contextFamily (V : Context theory) (support : Supported identityProgram V V) :
    ChosenContextFamily identifications :=
  ⟨fun _ => V, {
    representative := fun _ => support
    unit := fun _ => identityComparison_supported identityProgram identityProgram rfl support
    composition := fun _ _ =>
      identityComparison_supported identityProgram (identityProgram.comp identityProgram)
        identityComposite.symm support }, by
    intro a
    change Empty at a
    cases a⟩

/-- The larger chosen context keeps both read declarations of the original theory. -/
abbrev upper := contextFamily fullContext supportFull

/-- The smaller chosen context is the unchanged proper read of the existing fixture. -/
abbrev lower := contextFamily selectedContext supportSelected

/-- Restriction uses inclusion of the original declarations. -/
theorem inside : lower ≤ upper :=
  fun _ d _ => full_keeps d

/-- Strictness is witnessed by the actual discarded second read. -/
theorem context_pair_proper :
    Declaration.total false ∈ (upper.val point).kept ∧
      Declaration.total false ∉ (lower.val point).kept :=
  ⟨full_keeps _, merged_retains_only_designated_read.1⟩

/-- Fix the original value-only shared vocabulary at the original theory index. -/
abbrev names (i : Index) : Subsignature valueSignature (choices.presentation i).signature := valueNames

/-- The identity retains the original fixed carrier, with its empty operation family. -/
def kept {i l : Index} (f : i ⟶ l) : ComparisonWitness
    ((choices.rep f).comp (sharedNameInterpretation
      (P := choices.presentation i) (Q := choices.presentation i) (names i) (names i)))
    (sharedNameInterpretation (P := choices.presentation i) (Q := choices.presentation l)
      (names i) (names l)) where
  sorts := rfl
  total o := nomatch o
  quantity q := nomatch q

/-- The chosen shared comparison has no primitive trees outside the retained context. -/
theorem trees (V : ChosenContextFamily identifications) {i l : Index} (f : i ⟶ l) :
    ComparisonSupported (kept f)
      (RetainedPointwise.rawSharedContext
        (K := sharedPrimitiveTheory (P := choices.presentation i) (names i))
        (P := choices.presentation i) (B := choices.presentation i)
        (names i) (names i) (V.val i)) (V.val l) where
  total o := nomatch o.1
  quantity q := nomatch q.1

end SHIGURE.SemanticChanges.TensorTheory.TensorObservationExample.Indexed
