import Formal.SHIGURE.Part3.ConstrainedChanges.FixedTransportCompletion
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeModelStateTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.NativeRecordPathExamples

/-! # Original admissible changes and arbitrary triangle completions

Theorem 8.16 and Construction 8.17 meet on the same original interpreted model
map. A completion can have arbitrary vertices and an arbitrary supplied fixed
identification α. Its normalized missing edge is used directly in the original
Part I word evaluation. No operation-preservation property is required of that
missing edge.

## Implementation notes

The original record supplies its independent endpoint Law and primitive tests.
The existing fixed-completion inverse constructs all lifts; its normalization
uses all three components of α. The concrete projection retains its original
Boolean witness and has a valid lift which fails operation preservation.
-/

universe u v j hj

noncomputable section

namespace SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion

open CategoryTheory SHIGURE.SemanticChanges VariableNativeRecords

variable {S T : Theory.{u}} {J : Decorations.{u,j,hj} S T}
  {extra : Raw J → Prop} (x : Adm J extra)

/-- The actual original model arrow, built from this record's primitive tests.
This is the Part I arrow used by Theorem 8.16. -/
def originalMap :
    (sourceModel J extra).obj x ⟶
      (original J x.obj).interpretation.pullback.obj ((targetModel J extra).obj x) :=
  (original J x.obj).change.actualModelHom x.property.1 x.property.2.1 x.property.2.2.1

/-- Reading the constructed model map returns the complete original sorted state family. -/
theorem originalMap_whole : (originalMap x).hom.onSort = (original J x.obj).change.f := rfl

variable (s : S.signature.SortType)
  (D : Set ((original J x.obj).change.Y.carrier ((original J x.obj).interpretation.onSort s)))

/-- All actual triangle completions for the original H and the given subset inclusion.
The missing edge is a function between the original state carriers. -/
abbrev Completion :=
  FixedTransportCompletion.Completion
    (asHom ((original J x.obj).change.f s)) (asHom (Subtype.val : D → _))

/-- Every arbitrary lift satisfying the original pointwise triangle equation
constructs a completion with the same original H. -/
def ofLift (m : D → (original J x.obj).change.X.carrier s)
    (hm : ∀ z, (original J x.obj).change.f s (m z) = z.val) : Completion x s D :=
  FixedTransportCompletion.ofTransport
    (⟨asHom m, by ext z; exact hm z⟩ :
      Transport (asHom ((original J x.obj).change.f s)) (asHom (Subtype.val : D → _)))

/-- The normalized missing edge recovers the whole original lift, on its full domain. -/
theorem normalize_ofLift (m : D → (original J x.obj).change.X.carrier s)
    (hm : ∀ z, (original J x.obj).change.f s (m z) = z.val) :
    (FixedTransportCompletion.normalize (ofLift x s D m hm)).map = asHom m :=
  congrArg Transport.map (FixedTransportCompletion.normalize_ofTransport _)

variable (d : Completion x s D)

/-- The complete fixed identification α discharges the original pointwise equation.
This is the equation consumed by the actual interpreted-word theorem. -/
theorem normalized_comm (z : D) :
    (originalMap x).hom.onSort s ((FixedTransportCompletion.normalize d).map z) = z.val :=
  ConcreteCategory.congr_hom (FixedTransportCompletion.normalize d).comm z

/-- Every executable original word after the normalized arbitrary lift has its
actual translated domain, including translations with strict binders. -/
theorem normalized_word_dom {t : S.signature.SortType}
    (w : OperationWord S.signature s t) (z : D)
    (hz : (FixedTransportCompletion.normalize d).map z ∈
      w.domain ((sourceModel J extra).obj x).obj) :
    z.val ∈ w.translatedDomain (original J x.obj).interpretation
      ((targetModel J extra).obj x).obj :=
  NativeModelTransport.word_dom (originalMap x) D
    (FixedTransportCompletion.normalize d).map (normalized_comm x s D d) w z hz

/-- Theorem 8.16 for every actual completion: observations of the actual
translated AST agree with the original word after the α-normalized missing edge. -/
theorem normalized_word_observation {t : S.signature.SortType}
    (w : OperationWord S.signature s t) (z : D)
    (hz : (FixedTransportCompletion.normalize d).map z ∈
      w.domain ((sourceModel J extra).obj x).obj)
    {O : Type v} (o₁ : (original J x.obj).change.X.carrier t → O)
    (o₀ : (original J x.obj).change.Y.carrier ((original J x.obj).interpretation.onSort t) → O)
    (observes : ∀ y, o₀ ((original J x.obj).change.f t y) = o₁ y) :
    o₀ ((w.translatedEval (original J x.obj).interpretation
      ((targetModel J extra).obj x).obj z.val).get
        (normalized_word_dom x s D d w z hz)) =
      o₁ ((w.eval ((sourceModel J extra).obj x).obj
        ((FixedTransportCompletion.normalize d).map z)).get hz) :=
  NativeModelTransport.word_observation (originalMap x) D
    (FixedTransportCompletion.normalize d).map (normalized_comm x s D d) w z hz o₁ o₀ observes

/-- The full original comparison, including all α components, is recovered
from equality of the normalized whole missing maps. -/
theorem comparison_recovery {e : Completion x s D} (f : d ⟶ e) :
    FixedTransportCompletion.comparisonOfNormalizeEq
      (FixedTransportCompletion.normalize_comparison f) = f :=
  FixedTransportCompletion.comparisonOfNormalizeEq_eq f

namespace ProjectionExample

open NativeTransportExamples

/-- The original noninvertible projection, before its independent admission tests. -/
def entry : Entry theory theory :=
  ⟨Interpretation.identity theory, ⟨source.obj, target.obj, fun _ z => z.1⟩⟩

/-- The projection's primitive tests come from its original actual model arrow. -/
theorem primitive_tests : entry.change.rawPrimitivePreserves :=
  entry.change.preserves_of_hom source.property target.property projection (fun _ _ => rfl)

/-- A discrete original Boolean witness is retained independently of the semantic projection. -/
def admitted (b : Bool) : Adm NativeRecordPathExamples.marks (fun _ => True) :=
  ⟨record NativeRecordPathExamples.marks entry ⟨b⟩,
    ⟨source.property, target.property, primitive_tests, trivial⟩⟩

/-- Whole recovery retains the original interpretation, both models and the noninvertible H. -/
theorem original_recovery (b : Bool) :
    original NativeRecordPathExamples.marks (admitted b).obj = entry := rfl

/-- The valid nonpreserving lift constructs a genuine completion for the original record. -/
def completion (b : Bool) : Completion (admitted b) () Set.univ :=
  ofLift (admitted b) () Set.univ (fun z => lift z.val) (fun _ => rfl)

/-- Normalization preserves the complete valid lift on every original visible state. -/
theorem whole_lift_recovery (b : Bool) :
    (FixedTransportCompletion.normalize (completion b)).map =
      asHom (fun z : (Set.univ : Set Bool) => lift z.val) :=
  normalize_ofLift (admitted b) () Set.univ (fun z => lift z.val) (fun _ => rfl)

/-- A constant false lift fails the original triangle equation at the state true. -/
theorem wrong_lift_rejected :
    ¬ ∀ z : (Set.univ : Set Bool), entry.change.f () (false, false) = z.val := by
  intro h
  exact Bool.false_ne_true (h ⟨true, Set.mem_univ _⟩)

/-- The lift accepted by the original triangle still fails the primitive operation equation. -/
theorem accepted_lift_not_preserving :
    ¬ ∀ z : Bool, lift (target.obj.total () (Assignment.cons z Assignment.empty)) =
      source.obj.total () (Assignment.cons (lift z) Assignment.empty) :=
  lift_not_preserving

end ProjectionExample

end SHIGURE.ConstrainedChanges.NativeRecordTransportCompletion
