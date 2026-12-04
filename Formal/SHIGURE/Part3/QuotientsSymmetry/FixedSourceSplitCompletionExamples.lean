import Formal.SHIGURE.Part3.QuotientsSymmetry.FixedSourceSplitCompletion

/-! # Fixed-identification examples with a nontrivial named operation

Chapter 9.3's source-only completion keeps the specified identification.
The second Boolean coordinate is observed and toggled by the named operation;
the first is an unobserved choice of representative. Two completions with
literally the same split diagram and different fixed identifications classify
two different preserving idempotents. A preserving involution supplies a
negative instance for idempotence.
-/

namespace SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples

open CategoryTheory SHIGURE.ConstrainedChanges WalkingSplit

/-- A genuine unary operation changes the observed Boolean coordinate. -/
abbrev system : UnarySystem Unit Bool where
  State := Bool × Bool
  operation _ x := (x.1, !x.2)
  observe x := x.2

/-- The observed-coordinate quotient retains the nontrivial operation. -/
abbrev quotientSystem : UnarySystem Unit Bool where
  State := Bool
  operation _ := Bool.not
  observe := id

/-- The quotient forgets only the unobserved coordinate. -/
def quotientMap : system ⟶ quotientSystem where
  toFun x := x.2
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- Choose the specified Boolean as the unobserved representative coordinate. -/
def sectionMap (a : Bool) : quotientSystem ⟶ system where
  toFun b := (a, b)
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- Positive split instance: both constant representative choices preserve the operation. -/
def splitting (a : Bool) : FixedSourceSplitting system where
  target := quotientSystem
  q := quotientMap
  s := sectionMap a
  section_q := by apply UnarySystem.Hom.ext; rfl

/-- The composite is an actual preserving projection onto a two-state image. -/
theorem splitting_idempotent (a : Bool) :
    ((splitting a).q ≫ (splitting a).s) ≫ ((splitting a).q ≫ (splitting a).s) =
      (splitting a).q ≫ (splitting a).s :=
  (splitting a).idempotent.property

/-- The involution changes only the unobserved coordinate and preserves the named operation. -/
def flip : system ⟶ system where
  toFun x := (!x.1, x.2)
  operation_comm _ _ := rfl
  observe_comm _ := rfl

/-- The preserving comparison is invertible, with a nonidentity original-state component. -/
def flipIso : system ≅ system where
  hom := flip
  inv := flip
  hom_inv_id := by
    apply UnarySystem.Hom.ext
    funext x
    rcases x with ⟨a, b⟩
    cases a <;> rfl
  inv_hom_id := by
    apply UnarySystem.Hom.ext
    funext x
    rcases x with ⟨a, b⟩
    cases a <;> rfl

/-- Negative idempotence instance: a preserving involution need not be idempotent. -/
theorem flip_not_idempotent : ¬ flip ≫ flip = flip := by
  intro h
  have hstate := congrArg (fun f : system ⟶ system => (f.toFun (false, false)).1) h
  exact Bool.false_ne_true hstate

/-- An honest fixed-source splitting gives a positive identity-identification completion. -/
def plainCompletion : SourceSplitCompletion system :=
  sourceCompletionOfSplitting (splitting false)

/-- The same diagram carries a different fixed identification of the original object. -/
def twistedCompletion : SourceSplitCompletion system :=
  diagramCompletionObj sourceInclusion (fixedSourceDiagram system)
    (diagram (splitting false).toSplitting)
    (Discrete.natIso (fun _ => flipIso))

/-- The two completions have exactly the same underlying whole diagram. -/
theorem same_underlying_diagram : plainCompletion.fst = twistedCompletion.fst := rfl

/-- Positive readout: identity identification selects the `false` representative. -/
theorem plain_idempotent_value (x : system.State) :
    (((sourceCompletionIdempotents.{0, 0} system).obj plainCompletion).as.val.toFun x) =
      (false, x.2) := by
  rw [sourceCompletionIdempotents_map]
  change (((𝟙 system ≫ (diagram (splitting false).toSplitting).map q) ≫
    (diagram (splitting false).toSplitting).map s ≫ 𝟙 system).toFun x) = _
  rw [diagram_map_q, diagram_map_s]
  rfl

/-- Fixed-identification transport changes the chosen representative to `true`. -/
theorem twisted_idempotent_value (x : system.State) :
    (((sourceCompletionIdempotents.{0, 0} system).obj twistedCompletion).as.val.toFun x) =
      (true, x.2) := by
  rw [sourceCompletionIdempotents_map]
  change (((flip ≫ (diagram (splitting false).toSplitting).map q) ≫
    (diagram (splitting false).toSplitting).map s ≫ flip).toFun x) = _
  rw [diagram_map_q, diagram_map_s]
  rfl

/-- Negative comparison instance: identical whole diagrams with different fixed
identifications can lie in different components of the actual completion groupoid. -/
theorem no_comparison_plain_twisted : IsEmpty (plainCompletion.{0} ⟶ twistedCompletion.{0}) := by
  refine ⟨fun β => ?_⟩
  have h := Discrete.eq_of_hom ((sourceCompletionIdempotents.{0, 0} system).map β)
  have hv := congrArg (fun N : FixedSourceIdempotent system =>
    (N.val.toFun (false, false)).1) h
  change ((((sourceCompletionIdempotents.{0, 0} system).obj plainCompletion).as.val.toFun
    (false, false)).1) =
      ((((sourceCompletionIdempotents.{0, 0} system).obj twistedCompletion).as.val.toFun
        (false, false)).1) at hv
  rw [plain_idempotent_value, twisted_idempotent_value] at hv
  exact Bool.false_ne_true hv

/-- Positive comparison instance: every canonical completion retains its identity comparison. -/
theorem identity_comparison : Nonempty (plainCompletion.{0} ⟶ plainCompletion.{0}) := ⟨𝟙 _⟩

/-- The source-only completion equivalence applies to the actual nontrivial operation system. -/
noncomputable def classification :
    SourceSplitCompletion system ≌ Discrete (FixedSourceIdempotent system) :=
  sourceCompletionIdempotentsEquivalence system

end SHIGURE.QuotientsSymmetry.FixedSourceSplitExamples
