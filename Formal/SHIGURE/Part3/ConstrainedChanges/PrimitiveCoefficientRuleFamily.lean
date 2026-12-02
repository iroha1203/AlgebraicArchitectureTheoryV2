import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientEndpointTransport

/-!
# Coefficient changes of the original admissible rules

The independent predicate tests the two actual endpoint Laws and the
preservation of the recorded state. The raw action on these very records
determines the comparison into changes of lawful models. Applying that
comparison after evaluation of the rule syntax retains the original carrier
state under the given coefficient action.
-/

universe b hb w hw c hc k l hk hl j hj z

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientRules

open CategoryTheory SHIGURE.SemanticChanges
open PrimitiveRecords PrimitiveOutputRules PrimitiveCoefficientDiagrams
open PrimitiveCoefficientReadout PrimitiveCoefficientReadoutTransport

variable {B : Type b} [Category.{hb} B]
  {W : Pseudofunctor (LocallyDiscrete B) Cat.{hw,w}}
  {C : Pseudofunctor (LocallyDiscrete B) Cat.{hc,c}} {p : FamilyComparison W C}
  {P : W.ObjectProperty} [P.IsClosedUnderMapObj]
  {K : B → Cat.{hk,k}} {L : B → Cat.{hl,l}}
  {s : ∀ a, K a ⥤ W.obj ⟨a⟩} {t : ∀ a, L a ⥤ W.obj ⟨a⟩}
  {J : ∀ a, Decorations.{_,_,_,_,_,_,j,hj} (s a ⋙ p.app a) (t a ⋙ p.app a)}
  {G : Shape.{z}} {aux : B → G.Aux → Type (max k l hc j)}
  {O : ∀ a, Operations G (Raw (J a)) (aux a)}
  {pres extra : ∀ a, Raw (J a) → Prop} {auxGood : ∀ a i, Set (aux a i)}
  {T : ∀ a, RulePresentation (O a).rules} {U : RuleFamilyTransport T}
  (H : RuleAdmissibility U (coefficientPredicates P O pres extra auxGood))
  (A : RawRuleRecordTransport (fun a => (O a).rules))
  (objects : ∀ {a b : B} (f : a ⟶ b) x, (A.map f).obj x = (U.raw f).onData none x)
  (β : RawDiagramTransport W C p A (fun a => rawDiagram (s a) (t a) (p.app a) (J a)))
  [∀ a, (p.app a).Faithful]
  (lift : ∀ a, PointwiseLift (s a) (t a) (p.app a) (J a) (P.prop ⟨a⟩) (pres a))

include β lift in
/-- The forgetful comparison for the same admissible rule family, built from its untested
coefficient squares and the primitive lifting of its original carrier states. -/
def coefficientChangeComparison :
    FamilyComparison (H.semanticFamily A objects) (changeFamily P.fullsubcategory) :=
  changeComparison (H.semanticFamily A objects) P.fullsubcategory (readout (A.restrict H objects) lift)
    (sourceTransport (A.restrict H objects) β lift) (targetTransport (A.restrict H objects) β lift)
    (modelStateSquare (A.restrict H objects) β lift)

/-- The actual lawful arrow displays the state map of this independently admissible record. -/
theorem coefficientChangeComparison_state (a : B) (x : (H.semanticFamily A objects).obj ⟨a⟩) :
    ((P.prop ⟨a⟩).ι ⋙ p.app a).map (((coefficientChangeComparison H A objects β lift).app a).obj x).of.hom =
      state (J a) x.obj :=
  changes_state (s a) (t a) (p.app a) (J a) (P.prop ⟨a⟩) (pres a) (extra a) (lift a) x

/-- The source of the lawful coefficient square is the source comparison of the raw diagram. -/
theorem coefficientChangeComparison_left {a b : B} (f : a ⟶ b) (x : (H.semanticFamily A objects).obj ⟨a⟩) :
    (((coefficientChangeComparison H A objects β lift).naturality f).hom.app x).iso.hom.left.hom =
      (β.sourceIso f x.obj).hom := rfl

/-- The target of the lawful coefficient square is the target comparison of the same raw diagram. -/
theorem coefficientChangeComparison_right {a b : B} (f : a ⟶ b) (x : (H.semanticFamily A objects).obj ⟨a⟩) :
    (((coefficientChangeComparison H A objects β lift).naturality f).hom.app x).iso.hom.right.hom =
      (β.targetIso f x.obj).hom := rfl

include β lift in
/-- Evaluate the quotient syntax in its own admissible records and then read their actual
changes, with the coefficient action on both the carrier maps and primitive structures. -/
def coefficientGeneratedChanges (words : RuleComparisonWords U)
    (meaning : RuleWordMeanings words (A.restrict H objects))
    (sound : ∀ a, LocallySound (O a).rules (coefficientPredicates P O pres extra auxGood a))
    (relations : ∀ a, RelationsSound (T a)) :
    FamilyComparison (generatedSyntaxRuleFamily words) (changeFamily P.fullsubcategory) :=
  (H.evaluationPseudonatural words A objects meaning sound relations).comp
    (coefficientChangeComparison H A objects β lift)

/-- Applying the generated change to the carrier display recovers the evaluated candidate's state. -/
theorem coefficientGeneratedChanges_state (words : RuleComparisonWords U)
    (meaning : RuleWordMeanings words (A.restrict H objects))
    (sound : ∀ a, LocallySound (O a).rules (coefficientPredicates P O pres extra auxGood a))
    (relations : ∀ a, RelationsSound (T a)) (a : B) (x : SyntaxGroupoid (T a)) :
    ((P.prop ⟨a⟩).ι ⋙ p.app a).map
      (((coefficientGeneratedChanges H A objects β lift words meaning sound relations).app a).obj x).of.hom =
      state (J a) x.as.as.candidate.eval :=
  coefficientChangeComparison_state H A objects β lift a
    (((H.evaluationPseudonatural words A objects meaning sound relations).app a).obj x)

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientRules
