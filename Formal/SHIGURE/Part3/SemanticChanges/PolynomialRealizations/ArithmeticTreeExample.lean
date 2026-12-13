import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticSortLaws
import Formal.SHIGURE.Part3.SemanticChanges.NativeCopyingSharedTheoryArrowExamples

/-! # Empty target Law names and a wrong named premise

Both ends use the same two operations. The original arrow between the
two different indices has the identity primitive translation. The first
test reads no target Law. In the second test every name is present but
the prescribed leaf has the wrong coefficient.
-/

noncomputable section
namespace SHIGURE.PolynomialRealizations.ArithmeticTreeExample

open CategoryTheory DeclarationContext SemanticChanges ArithmeticTheory
open NativeCopyingTotalConsumers.SharedTheoryArrowExamples (Index chosen ctx jump)

/-- The original observation symbols are total. -/
local instance noRelations (i : Index) : IsEmpty (chosen.presentation i).signature.Rel :=
  ⟨fun r => nomatch r⟩

/-- The two vertex presentations have no partial symbol. -/
local instance noPartials (i : Index) : IsEmpty (chosen.presentation i).signature.Partial :=
  ⟨fun p => nomatch p⟩

/-- Only the source has an additional name. All translations use reflexivity. -/
def sourceOnly : ContextEquations ℤ chosen where
  Name i := {_u : Unit // i = 0}
  law _ _ := ⟨[false], false, .var .here, .var .here⟩
  tree _ _ := .refl (Γ := [false]) (s := false) (.var .here)

/-- No leaf names are required, even by the translation of the source equation. -/
def selected : sourceOnly.Context :=
  ⟨⟨ctx, fun _ => Set.univ⟩, fun _ _ _ => Set.subset_univ _,
    fun _ _ _ => ⟨Set.empty_subset _, Set.subset_univ _⟩⟩

/-- The tree checks in every supported restriction, including the empty Law target. -/
theorem source_supported : sourceOnly.Supported where
  weaken _ _ _ := rfl
  check C {_ _} f a :=
    LawTree.Checks.refl _ (C.property.2 f a.val a.property).2

/-- A real nonidentity index arrow acts on both kinds of model despite an empty target. -/
theorem empty_target :
    Nonempty (sourceOnly.atIndex selected 0).index ∧
    IsEmpty (sourceOnly.atIndex selected 1).index ∧
    Permitted (S := sourceOnly.atIndex selected 0) (T := sourceOnly.atIndex selected 1)
      (sourceOnly.arrow selected jump) :=
  ⟨⟨⟨⟨(), rfl⟩, Set.mem_univ _⟩⟩,
    ⟨fun a => (show (1 : Index) ≠ 0 by decide) a.val.property⟩,
    sourceOnly.acts source_supported selected jump⟩

/-- Translate both names by the second one, but now the two coefficients differ. -/
def wrong : ContextEquations ℤ chosen where
  Name _ := Bool
  law _ b := ⟨[false], false, .add (.var .here) (.var .here),
    .smul (if b then 2 else 1) (.var .here)⟩
  tree _ _ := .leaf true

/-- Every primitive and every chosen name is available. -/
def both : wrong.Context :=
  ⟨⟨ctx, fun _ => Set.univ⟩, fun _ _ _ => Set.subset_univ _,
    fun _ _ _ => ⟨Set.subset_univ _, Set.empty_subset _⟩⟩

/-- Translate the first equation along the actual arrow. -/
def goal : ArithmeticEquation ℤ (wrong.atIndex both 1).theory.obj.signature :=
  imageLaw (S := wrong.atIndex both 0) (T := wrong.atIndex both 1)
    ((wrong.base both).property.representative jump).restrictedInterpretation
    ⟨false, Set.mem_univ _⟩

private def coefficient {sig : Signature} (e : ArithmeticEquation ℤ sig) : ℤ :=
  match e.2.2.right with
  | .smul n _ => n
  | _ => 0

/-- The original name works and the chosen replacement fails. -/
theorem entry_test : wrong.Entry both 1 false goal ∧ ¬ wrong.Entry both 1 true goal := by
  refine ⟨⟨Set.mem_univ _, rfl⟩, ?_⟩
  rintro ⟨_, h⟩
  exact (show (2 : ℤ) ≠ 1 by decide) (congrArg coefficient h)

/-- Another leaf would work, but cannot be used for this fixed tree. -/
theorem check_test :
    LawTree.Checks ((wrong.base both).val 1) (wrong.Entry both 1) (.leaf false) goal ∧
    ¬ LawTree.Checks ((wrong.base both).val 1) (wrong.Entry both 1) (.leaf true) goal := by
  refine ⟨.leaf entry_test.1, ?_⟩
  intro h
  cases h with
  | leaf he => exact entry_test.2 he

/-- Closure alone cannot turn an incorrect translation into a supported one. -/
theorem unsupported : ¬ wrong.Supported :=
  fun h => check_test.2 (h.check both jump ⟨false, Set.mem_univ _⟩)

open NativeCopyingTotalConsumers.ObservationFixture (presentation declarations)

/-- The intermediate argument is a primitive observation at the state variable. -/
private def observe : RealizationFamilies.PolynomialTerm ℤ presentation.signature [false] true :=
  .total false (fun i => .var (by
    rcases i with ⟨s, i⟩
    cases i with
    | here => exact .here
    | there i => exact nomatch i))

/-- The extra input in the first reflexivity is unused. The substitution proof
still invokes the observation, which must therefore remain available. -/
def intermediate : LawTree ℤ Empty presentation :=
  .subst [false] (.refl (Γ := [true]) (.zero false))
    (n := 1) (fun _ => .refl observe)

/-- The operation is absent from the conclusion but required in the proof. -/
theorem intermediate_support :
    Declaration.total false ∈ intermediate.primitives ∧
    Declaration.total false ∉ ArithmeticSupport.names (P := presentation) (k := ℤ)
      ⟨[false], false, .zero (sig := presentation.signature) false, .zero (sig := presentation.signature) false⟩ ∧ intermediate.uses = ∅ := by
  refine ⟨.inr (Set.mem_iUnion.mpr ⟨0, .inr (.inr (.inl (Set.mem_insert _ _)))⟩), ?_, ?_⟩
  · simp [ArithmeticSupport.names, ArithmeticSupport.symbols, Declaration.sorts]
  · simp [intermediate, LawTree.uses]

/-- A checked simultaneous substitution with no target Law leaf. -/
theorem intermediate_checked :
    LawTree.Checks declarations (fun _ _ => False) intermediate
      ⟨[⟨false, Set.mem_univ _⟩], ⟨false, Set.mem_univ _⟩, .zero _, .zero _⟩ := by
  let obs := (ArithmeticSupport.select (P := presentation) (U := declarations)
    ⟨[false], true, observe, observe⟩ (Set.subset_univ _)).2.2.left
  let θ : ArithmeticSubstitution ℤ (Selected.signature declarations)
      [⟨true, Set.mem_univ _⟩] [⟨false, Set.mem_univ _⟩] := fun i => by
    cases i with
    | here => exact obs
    | there i => exact nomatch i
  refine LawTree.Checks.subst (U := declarations) (entry := fun (_ : Empty) _ => False) (q := fun _ => .refl observe) (Δ := [false]) (Set.subset_univ _) θ θ
    (LawTree.Checks.refl (U := declarations) (Γ := [true]) (.zero (k := ℤ) (sig := presentation.signature) false) (Set.subset_univ _)) ?_
  intro t i
  cases i with
  | here => exact .refl observe (Set.subset_univ _)
  | there i => exact nomatch i

end SHIGURE.PolynomialRealizations.ArithmeticTreeExample
