import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveCoefficientRuleFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PointedCoefficientFamily

/-!
# Conditional solutions under the actual coefficient change

The two pullbacks in Construction 8.8 use the forgetful comparison obtained
from the original raw states. The first identification is with the actual
coefficient extension of a single realization at the ground ring. Discrete
evaluation can depend on this identification. The second projection records
its value and membership in the chosen subfunctor.
-/

universe r w hw c hc k l hk hl j hj z e

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveCoefficientRules

open CategoryTheory SHIGURE.SemanticChanges
open PrimitiveRecords PrimitiveOutputRules PrimitiveCoefficientDiagrams
open PrimitiveCoefficientReadout PrimitiveCoefficientReadoutTransport

variable {k₀ : Type r} [CommRing k₀]
  {W : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} k₀)) Cat.{hw,w}}
  {C : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} k₀)) Cat.{hc,c}} {p : FamilyComparison W C}
  {P : W.ObjectProperty} [P.IsClosedUnderMapObj]
  {K : CommAlgCat.{r} k₀ → Cat.{hk,k}} {L : CommAlgCat.{r} k₀ → Cat.{hl,l}}
  {s : ∀ a, K a ⥤ W.obj ⟨a⟩} {t : ∀ a, L a ⥤ W.obj ⟨a⟩}
  {J : ∀ a, Decorations.{_,_,_,_,_,_,j,hj} (s a ⋙ p.app a) (t a ⋙ p.app a)}
  {G : Shape.{z}} {aux : CommAlgCat.{r} k₀ → G.Aux → Type (max k l hc j)}
  {O : ∀ a, Operations G (Raw (J a)) (aux a)}
  {pres extra : ∀ a, Raw (J a) → Prop} {auxGood : ∀ a i, Set (aux a i)}
  {T : ∀ a, RulePresentation (O a).rules} {U : RuleFamilyTransport T}
  (H : RuleAdmissibility U (coefficientPredicates P O pres extra auxGood))
  (A : RawRuleRecordTransport (fun a => (O a).rules))
  (objects : ∀ {a b : CommAlgCat.{r} k₀} (f : a ⟶ b) x, (A.map f).obj x = (U.raw f).onData none x)
  (β : RawDiagramTransport W C p A (fun a => rawDiagram (s a) (t a) (p.app a) (J a)))
  [∀ a, (p.app a).Faithful]
  (lift : ∀ a, PointwiseLift (s a) (t a) (p.app a) (J a) (P.prop ⟨a⟩) (pres a))
  (side : EndpointChoice) (a₀ : ModelGroupoid (P.fullsubcategory.obj ⟨CommAlgCat.of k₀ k₀⟩))

/-- Independent admissible records at a coefficient algebra retain all their original comparisons. -/
local instance coefficientFiberIsGroupoid (a : CommAlgCat.{r} k₀) : IsGroupoid ((H.semanticFamily A objects).obj ⟨a⟩) :=
  inferInstanceAs (IsGroupoid (AdmissibleGroupoid (O a).rules (coefficientPredicates P O pres extra auxGood a)))

/-- Fix either true endpoint of the actual rule changes over the extension of the ground model. -/
abbrev coefficientEndpointFamily :=
  pointedEndpointRecordFamily P.fullsubcategory (H.semanticFamily A objects)
    (coefficientChangeComparison H A objects β lift) side a₀

/-- A chosen identification glues an independently admissible record to the actual coefficient point. -/
def coefficientFixedRecord (a : CommAlgCat.{r} k₀) (x : (H.semanticFamily A objects).obj ⟨a⟩)
    (α : (side.functor _).obj ((readout (A.restrict H objects) lift a).obj x) ≅
      ((coefficientRealizationPoint (modelComparisonFamily P.fullsubcategory) a₀).app a).obj ⟨PUnit.unit⟩) :
    (coefficientEndpointFamily H A objects β lift side a₀).obj ⟨a⟩ :=
  ⟨x, ⟨PUnit.unit⟩, α⟩

variable (E : CommAlgCat.{r} k₀ ⥤ Type e) (V : Subfunctor E)
  (ev : FamilyComparison (coefficientEndpointFamily H A objects β lift side a₀) (discreteValueFamily E))

/-- Impose the subfunctor condition on the endpoint fiber of the same rule comparison. -/
abbrev coefficientConditionalFamily :=
  pointedConditionalRecordFamily P.fullsubcategory (H.semanticFamily A objects)
    (coefficientChangeComparison H A objects β lift) side a₀ E V ev

/-- Every independent record satisfying the evaluation condition gives a solution of Equation (8.1). -/
def coefficientConditionalRecord (a : CommAlgCat.{r} k₀) (x : (H.semanticFamily A objects).obj ⟨a⟩)
    (α : (side.functor _).obj ((readout (A.restrict H objects) lift a).obj x) ≅
      ((coefficientRealizationPoint (modelComparisonFamily P.fullsubcategory) a₀).app a).obj ⟨PUnit.unit⟩)
    (mem : ((ev.app a).obj (coefficientFixedRecord H A objects β lift side a₀ a x α)).as ∈ V.obj a) :
    (coefficientConditionalFamily H A objects β lift side a₀ E V ev).obj ⟨a⟩ :=
  ⟨coefficientFixedRecord H A objects β lift side a₀ a x α, ⟨⟨_, mem⟩⟩, Iso.refl _⟩

variable (a : CommAlgCat.{r} k₀)
  (sound : LocallySound (O a).rules (coefficientPredicates P O pres extra auxGood a))
  (relations : RelationsSound (T a)) (x : SyntaxGroupoid (T a))

/-- Quotient evaluation lands in the independently tested records of this very rule family. -/
abbrev coefficientEvaluatedRecord : (H.semanticFamily A objects).obj ⟨a⟩ :=
  (evaluationFunctor (T a) (coefficientPredicates P O pres extra auxGood a) sound relations).obj x

variable (α : (side.functor _).obj ((readout (A.restrict H objects) lift a).obj
      (coefficientEvaluatedRecord H A objects a sound relations x)) ≅
    ((coefficientRealizationPoint (modelComparisonFamily P.fullsubcategory) a₀).app a).obj ⟨PUnit.unit⟩)
  (mem : ((ev.app a).obj (coefficientFixedRecord H A objects β lift side a₀ a
    (coefficientEvaluatedRecord H A objects a sound relations x) α)).as ∈ V.obj a)

/-- A generated candidate enters the same conditional family with its supplied identification and value test. -/
def coefficientConditionalCandidate :
    (coefficientConditionalFamily H A objects β lift side a₀ E V ev).obj ⟨a⟩ :=
  coefficientConditionalRecord H A objects β lift side a₀ E V ev a
    (coefficientEvaluatedRecord H A objects a sound relations x) α mem

/-- The conditional candidate has its original decorated record, specified endpoint identification,
and the evaluation computed with that very identification. -/
theorem coefficientConditionalCandidate_components :
    let q := coefficientConditionalCandidate H A objects β lift side a₀ E V ev a sound relations x α mem
    q.fst.fst.obj = x.as.as.candidate.eval ∧ q.fst.iso = α ∧ q.snd.as.val =
      ((ev.app a).obj (coefficientFixedRecord H A objects β lift side a₀ a
        (coefficientEvaluatedRecord H A objects a sound relations x) α)).as :=
  ⟨rfl, rfl, rfl⟩

/-- The two pullbacks retain the actual state of the evaluated candidate in the carrier category. -/
theorem coefficientConditionalCandidate_state :
    let q := coefficientConditionalCandidate H A objects β lift side a₀ E V ev a sound relations x α mem
    ((P.prop ⟨a⟩).ι ⋙ p.app a).map (((coefficientChangeComparison H A objects β lift).app a).obj q.fst.fst).of.hom =
      state (J a) x.as.as.candidate.eval :=
  coefficientChangeComparison_state H A objects β lift a
    (coefficientEvaluatedRecord H A objects a sound relations x)

/-- An arbitrary comparison in the conditional fiber still transports the chosen data on its raw square. -/
def coefficientConditionalWitnessComparison
    {q q' : (coefficientConditionalFamily H A objects β lift side a₀ E V ev).obj ⟨a⟩} (γ : q ⟶ q') :=
  decorationComparison (J a) γ.fst.fst.hom

end SHIGURE.ConstrainedChanges.PrimitiveCoefficientRules
