import Formal.SHIGURE.Part3.SemanticChanges.FixedRelationRepresentativeExample
import Formal.SHIGURE.Part3.SemanticChanges.NativeOriginalAlgebra
import Formal.SHIGURE.Part3.SemanticChanges.OriginalPredicateDescent
import Formal.SHIGURE.Part3.SemanticChanges.SelectedWordDescents
import Formal.SHIGURE.Part3.SemanticChanges.WrittenStageInputs
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Examples of original input and predicate descent

Boolean assignments distinguish two stage values and test whether a displayed
word retains a variable. The poset `Fin 2` shows that an epimorphism can fail
to supply the local lift needed in the descent of a predicate.
-/

open CategoryTheory

noncomputable section

namespace SHIGURE.SemanticChanges.OriginalDescentPredicateExamples

open ProgramTerm CanonicalPrimitive NativeCartesian

/-- The value that discards the Boolean input. -/
private def falseMap : Bool ⟶ Bool := ↾fun _ => false

/-- The identity and the constant-false value differ at `true`. -/
private theorem falseMap_ne_identity : falseMap ≠ 𝟙 Bool := by
  intro h
  exact Bool.noConfusion (show false = true from congrArg (fun f : Bool ⟶ Bool => f true) h)

/-- The identity graph computes at the identity input. Functionality excludes adding
the constant-false output at that same input. -/
theorem stageValue_identity_output :
    (StageValue.ofTotal (𝟙 Bool)).holds (𝟙 Bool) (𝟙 Bool) ∧
      ¬ ∃ p : StageValue Bool Bool, p.holds (𝟙 Bool) (𝟙 Bool) ∧ p.holds (𝟙 Bool) falseMap := by
  refine ⟨Category.id_comp _, ?_⟩
  rintro ⟨p, h, h'⟩
  exact falseMap_ne_identity (p.functional h' h)

/-- The identity presents truth. The empty sieve has no generic input. -/
theorem truth_and_empty_presentations :
    Nonempty (StageValue.DomainPresentation (⊤ : Sieve Bool)) ∧
      ¬ Nonempty (StageValue.DomainPresentation (⊥ : Sieve Bool)) :=
  ⟨⟨StageValue.DomainPresentation.truth Bool⟩, fun ⟨c⟩ => c.generic⟩

/-- The nonidentity arrow of the two-element chain. -/
private def chainStep : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)

/-- The identity word lifts the identity input. The other word ending in `1`
is epi, but a local lift over it would give an arrow from `1` back to `0`. -/
theorem chain_word_lifts :
    StageValue.WordLift (𝟙 (1 : Fin 2)) (𝟙 (1 : Fin 2)) ∧
      Epi chainStep ∧ ¬ StageValue.WordLift chainStep (𝟙 (1 : Fin 2)) := by
  refine ⟨⟨1, 𝟙 _, 𝟙 _, inferInstance, rfl⟩, ⟨fun _ _ _ => Subsingleton.elim _ _⟩, ?_⟩
  rintro ⟨U, e, w, he, _⟩
  letI : StrongEpi e := he
  letI : Mono e := ⟨fun _ _ _ => Subsingleton.elim _ _⟩
  letI : IsIso e := isIso_of_mono_of_strongEpi e
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (inv e ≫ w))

/-- The full guard on the Boolean input. -/
private abbrev fullGuard : MonoOver Bool := MonoOver.mk (𝟙 Bool)

/-- The identity word reads the full guard by the identity identification. -/
private def identityPredicate : WordDescent.Predicate (𝟙 Bool) (𝟙 Bool) fullGuard :=
  .identified (Iso.refl _) (Category.id_comp _)

/-- The identity input comparison descends both the full guard and its identity value. -/
theorem identity_descends :
    Nonempty (WordDescent.Predicate (𝟙 Bool) (𝟙 Bool) fullGuard) ∧
      Nonempty (WordDescent.Guarded (𝟙 Bool) (𝟙 Bool) fullGuard (𝟙 Bool)) :=
  ⟨⟨identityPredicate⟩, ⟨⟨identityPredicate, 𝟙 Bool, rfl⟩⟩⟩

/-- Reading a value on that full guard tests the specified arrow. -/
theorem fullGuard_reads_identity :
    identityPredicate.ReadsValue (𝟙 Bool) (𝟙 Bool) ∧
      ¬ identityPredicate.ReadsValue (𝟙 Bool) falseMap :=
  ⟨rfl, falseMap_ne_identity⟩

/-- The Boolean word with its two states identified. -/
private def collapse : Bool ⟶ Unit := ↾fun _ => ()

/-- The identity on the two Boolean states cannot factor through their common image. -/
private theorem collapse_not_identity (f : Unit ⟶ Bool) : collapse ≫ f ≠ 𝟙 Bool := by
  intro h
  have h₀ : f () = false := ConcreteCategory.congr_hom h false
  have h₁ : f () = true := ConcreteCategory.congr_hom h true
  exact Bool.noConfusion (h₀.symm.trans h₁)

/-- Collapsing the source word rules out both forms of predicate descent
and therefore the descent of a value on its guard. -/
theorem collapse_obstructs_descent :
    ¬ Nonempty (WordDescent.Predicate collapse (𝟙 Bool) fullGuard) ∧
      ¬ Nonempty (WordDescent.Guarded collapse (𝟙 Bool) fullGuard (𝟙 Bool)) := by
  have noPredicate : ¬ Nonempty (WordDescent.Predicate collapse (𝟙 Bool) fullGuard) := by
    rintro ⟨p⟩
    cases p with
    | identified e h => exact collapse_not_identity e.hom h
    | along p => exact collapse_not_identity p.input p.ordered
  exact ⟨noPredicate, fun ⟨p⟩ => noPredicate ⟨p.domain⟩⟩

/-- Reuse the single-sort signature whose only declaration is a unary relation. -/
private abbrev unaryTheory := FixedRelationRepresentativeExample.presentation.theory

/-- This model has a Boolean carrier and an empty unary relation. -/
private def boolModel : Model unaryTheory where
  obj :=
    { carrier _ := Bool
      total n := nomatch n
      relation _ := ∅
      partialDomain n := nomatch n
      partialValue n := nomatch n
      quantity n := nomatch n }
  property n := nomatch n.val

/-- The single variable of the original Boolean context. -/
private abbrev unary : List unaryTheory.signature.SortType := [()]

/-- The word of the Boolean variable in the native rule. -/
private abbrev unaryWord : Type := Intrinsic.Word (rule unaryTheory) boolModel unary

/-- The rule's designated word map retains the Boolean variable. -/
private abbrev unaryPresentation : unaryWord ⟶ Assignment boolModel.obj.carrier unary :=
  orderedInputPresentation (rule unaryTheory) unary boolModel.obj.carrier

/-- The constant word into `Bool` makes the true state unreachable. -/
private def falseWord : unaryWord ⟶ Bool := ↾fun _ => false

/-- The designated unary view exists. The fixed constant-false word into `Bool`
fails cancellation and cannot be the word of a view. -/
theorem unary_view_requires_epi :
    Nonempty (WrittenStage.View (rule unaryTheory) boolModel unary (Assignment boolModel.obj.carrier unary)) ∧
      ¬ Nonempty {v : WrittenStage.View (rule unaryTheory) boolModel unary Bool // v.word = falseWord} := by
  refine ⟨⟨WrittenStage.View.actual (rule unaryTheory) boolModel unary⟩, ?_⟩
  rintro ⟨⟨v, hv⟩⟩
  letI : Epi falseWord := hv ▸ v.epi
  exact falseMap_ne_identity ((cancel_epi falseWord).mp rfl)

/-- The unary word after identifying its outputs. -/
private def collapsedWord : unaryWord ⟶ Unit := ↾fun _ => ()

/-- The designated context reads both assignments. A context through `Unit`
would have to read both from its sole element. -/
theorem unary_context_requires_positions :
    Nonempty (OriginalContext boolModel unary (Assignment boolModel.obj.carrier unary) unaryPresentation) ∧
      ¬ Nonempty (OriginalContext boolModel unary Unit collapsedWord) := by
  refine ⟨⟨(originalAlgebra boolModel).target unary⟩, ?_⟩
  rintro ⟨c⟩
  letI : Epi unaryPresentation := orderedInputPresentation_epi (rule unaryTheory) unary boolModel.obj.carrier
  have surj : Function.Surjective unaryPresentation := surjective_of_epi unaryPresentation
  let a₀ : Assignment boolModel.obj.carrier unary := .cons false .empty
  let a₁ : Assignment boolModel.obj.carrier unary := .cons true .empty
  obtain ⟨w₀, hw₀⟩ := surj a₀
  obtain ⟨w₁, hw₁⟩ := surj a₁
  have same (w : unaryWord) : c.assignment () = unaryPresentation w :=
    congrArg (fun f : unaryWord ⟶ Assignment boolModel.obj.carrier unary => f w) c.ordered
  have h₀ : c.assignment () = a₀ := (same w₀).trans hw₀
  have h₁ : c.assignment () = a₁ := (same w₁).trans hw₁
  have different : false = true := congrArg (fun a : Assignment boolModel.obj.carrier unary => a.head) (h₀.symm.trans h₁)
  exact Bool.noConfusion different

end SHIGURE.SemanticChanges.OriginalDescentPredicateExamples
