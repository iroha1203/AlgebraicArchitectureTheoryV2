import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveOutputRuleFamily
import Formal.SHIGURE.Part3.ConstrainedChanges.PointedCoefficientFamily

/-! # Conditional records of the original rule family

Construction 8.8 applies twice to the admissible family of Definition 8.1.
The endpoint is computed by the forgetful comparison assembled from the
record readouts and their primitive transport squares. Evaluation can inspect
the identification of that endpoint with the extension of the chosen model.
Both independently admissible outputs and outputs obtained by quotient
evaluation enter the same two-fiber product.
-/

universe r g v w m hm s

noncomputable section

namespace SHIGURE.ConstrainedChanges.PrimitiveOutputRules

open CategoryTheory SHIGURE.SemanticChanges

variable {k : Type r} [CommRing k] {G : RuleShape.{g}}
  {R : CommAlgCat.{r} k → RuleData.{g,v} G}
  [∀ b, Groupoid.{w} ((R b).Data G.outputType)]
  {P : ∀ b, RulePresentation (R b)} {U : RuleFamilyTransport P} {Q : ∀ b, AdmissibleData (R b)}
  (H : RuleAdmissibility U Q) (A : RawRuleRecordTransport R)
  (objects : ∀ {a b : CommAlgCat.{r} k} (f : a ⟶ b) x, (A.map f).obj x = (U.raw f).onData G.outputType x)
  (F : Pseudofunctor (LocallyDiscrete (CommAlgCat.{r} k)) Cat.{hm,m})

/-- Each semantic fiber retains the full groupoid of independent admissible outputs. -/
local instance semanticFiberIsGroupoid (b : CommAlgCat.{r} k) : IsGroupoid ((H.semanticFamily A objects).obj ⟨b⟩) :=
  inferInstanceAs (IsGroupoid (AdmissibleGroupoid (R b) (Q b)))

variable (D : ∀ b : CommAlgCat.{r} k, (H.semanticFamily A objects).obj ⟨b⟩ ⥤ ChangeGroupoid (F.obj ⟨b⟩))
  (L : EndpointTransport (H.semanticFamily A objects) F (leftEndpoint (H.semanticFamily A objects) F D))
  (K : EndpointTransport (H.semanticFamily A objects) F (rightEndpoint (H.semanticFamily A objects) F D))
  (square : StateSquare (H.semanticFamily A objects) F D L K) (p : EndpointChoice)
  (a₀ : ModelGroupoid (F.obj ⟨CommAlgCat.of k k⟩))

/-- The endpoint family of the specified rules uses the constructed record comparison. -/
abbrev ruleEndpointFamily :=
  pointedEndpointRecordFamily F (H.semanticFamily A objects)
    (changeComparison (H.semanticFamily A objects) F D L K square) p a₀

/-- The first pullback uses the specified identification of the actual endpoint
of an independently admitted record with the base extension of the chosen model. -/
def fixedRecord (b : CommAlgCat.{r} k) (c : AdmissibleGroupoid (R b) (Q b))
    (α : (p.functor _).obj ((D b).obj c) ≅ ((coefficientRealizationPoint (modelComparisonFamily F) a₀).app b).obj ⟨PUnit.unit⟩) :
    (ruleEndpointFamily H A objects F D L K square p a₀).obj ⟨b⟩ :=
  ⟨c, ⟨PUnit.unit⟩, α⟩

variable (E : CommAlgCat.{r} k ⥤ Type s) (V : Subfunctor E)
  (ev : FamilyComparison (ruleEndpointFamily H A objects F D L K square p a₀) (discreteValueFamily E))

/-- Equation (8.1) on the full independent semantic family of these rules. -/
abbrev ruleConditionalFamily :=
  pointedConditionalRecordFamily F (H.semanticFamily A objects)
    (changeComparison (H.semanticFamily A objects) F D L K square) p a₀ E V ev

/-- Every independent admissible output with a fixed endpoint and an allowed evaluation
defines an object of Equation (8.1), retaining its actual value as the subset witness. -/
def conditionalRecord (b : CommAlgCat.{r} k) (c : AdmissibleGroupoid (R b) (Q b))
    (α : (p.functor _).obj ((D b).obj c) ≅ ((coefficientRealizationPoint (modelComparisonFamily F) a₀).app b).obj ⟨PUnit.unit⟩)
    (mem : ((ev.app b).obj (fixedRecord H A objects F D L K square p a₀ b c α)).as ∈ V.obj b) : (ruleConditionalFamily H A objects F D L K square p a₀ E V ev).obj ⟨b⟩ :=
  ⟨fixedRecord H A objects F D L K square p a₀ b c α, ⟨⟨_, mem⟩⟩, Iso.refl _⟩


/-- Projection of an independent solution recovers its full original record and its chosen
endpoint identification. The second projection recovers the evaluation of that pair. -/
theorem conditionalRecord_components (b : CommAlgCat.{r} k) (c : AdmissibleGroupoid (R b) (Q b))
    (α : (p.functor _).obj ((D b).obj c) ≅ ((coefficientRealizationPoint (modelComparisonFamily F) a₀).app b).obj ⟨PUnit.unit⟩)
    (mem : ((ev.app b).obj (fixedRecord H A objects F D L K square p a₀ b c α)).as ∈ V.obj b) :
    (conditionalRecord H A objects F D L K square p a₀ E V ev b c α mem).fst.fst = c ∧
      (conditionalRecord H A objects F D L K square p a₀ E V ev b c α mem).fst.iso = α ∧
      (conditionalRecord H A objects F D L K square p a₀ E V ev b c α mem).snd.as.val = ((ev.app b).obj (fixedRecord H A objects F D L K square p a₀ b c α)).as :=
  ⟨rfl, rfl, rfl⟩

/-- Arrows over the same two discrete evaluation values agree. -/
private theorem discreteComparisonUnique {W : Type s} {v w : Discrete W} (f g : v ⟶ w) : f = g :=
  Subsingleton.elim f g

/-- An actual admissible comparison preserving the chosen endpoint identification lifts
to Equation (8.1). Naturality into a discrete category forces the subset comparison. -/
def conditionalComparison (b : CommAlgCat.{r} k) {x y : (ruleConditionalFamily H A objects F D L K square p a₀ E V ev).obj ⟨b⟩}
    (γ : x.fst.fst ⟶ y.fst.fst)
    (comm : (p.functor _).map ((D b).map γ) ≫ y.fst.iso.hom = x.fst.iso.hom) : x ⟶ y := by
  let edge : x.fst ⟶ y.fst := endpointFiberHom _ _ γ comm
  have values : x.snd.as.val = y.snd.as.val :=
    (Discrete.eq_of_hom x.iso.hom).symm.trans
      ((Discrete.eq_of_hom ((ev.app b).map edge)).trans (Discrete.eq_of_hom y.iso.hom))
  exact ⟨edge, eqToHom (Discrete.ext (Subtype.ext values)), discreteComparisonUnique (W := E.obj b) _ _⟩

/-- The conditional comparison retains precisely the original record comparison,
including its transported witnesses and both primitive endpoint components. -/
theorem conditionalComparison_fst (b : CommAlgCat.{r} k) {x y : (ruleConditionalFamily H A objects F D L K square p a₀ E V ev).obj ⟨b⟩}
    (γ : x.fst.fst ⟶ y.fst.fst)
    (comm : (p.functor _).map ((D b).map γ) ≫ y.fst.iso.hom = x.fst.iso.hom) :
    (conditionalComparison H A objects F D L K square p a₀ E V ev b γ comm).fst.fst = γ := rfl

variable (b : CommAlgCat.{r} k) (sound : LocallySound (R b) (Q b)) (relations : RelationsSound (P b))


/-- Evaluate the quotient syntax using the same rules and then impose the fixed
identification and the evaluation condition of Construction 8.8. -/
def conditionalCandidate (x : SyntaxGroupoid (P b))
    (α : (p.functor _).obj ((D b).obj ((evaluationFunctor (P b) (Q b) sound relations).obj x)) ≅ ((coefficientRealizationPoint (modelComparisonFamily F) a₀).app b).obj ⟨PUnit.unit⟩)
    (mem : ((ev.app b).obj (fixedRecord H A objects F D L K square p a₀ b ((evaluationFunctor (P b) (Q b) sound relations).obj x) α)).as ∈ V.obj b) : (ruleConditionalFamily H A objects F D L K square p a₀ E V ev).obj ⟨b⟩ :=
  conditionalRecord H A objects F D L K square p a₀ E V ev b ((evaluationFunctor (P b) (Q b) sound relations).obj x) α mem

/-- The original evaluated candidate, including every decoration in its record,
is recovered from the two projections of the conditional object. -/
theorem conditionalCandidate_raw (x : SyntaxGroupoid (P b))
    (α : (p.functor _).obj ((D b).obj ((evaluationFunctor (P b) (Q b) sound relations).obj x)) ≅ ((coefficientRealizationPoint (modelComparisonFamily F) a₀).app b).obj ⟨PUnit.unit⟩)
    (mem : ((ev.app b).obj (fixedRecord H A objects F D L K square p a₀ b ((evaluationFunctor (P b) (Q b) sound relations).obj x) α)).as ∈ V.obj b) :
    (conditionalCandidate H A objects F D L K square p a₀ E V ev b sound relations x α mem).fst.fst.obj =
      x.as.as.candidate.eval := rfl

end SHIGURE.ConstrainedChanges.PrimitiveOutputRules


namespace SHIGURE.ConstrainedChanges.PrimitiveOutputRules

open CategoryTheory SHIGURE.SemanticChanges

universe u j hj

variable {k : Type r} [CommRing k] {G : Shape.{g}} {S T : Theory.{u}}
  {J : CommAlgCat.{r} k → VariableNativeRecords.Decorations.{u,j,hj} S T}
  {data : CommAlgCat.{r} k → G.Aux → Type (max (u + 1) j)}
  {O : ∀ a, Operations G (VariableNativeRecords.Raw (J a)) (data a)}
  {extra : ∀ a, VariableNativeRecords.Raw (J a) → Prop} {auxAllowed : ∀ a t, Set (data a t)}
  {P : ∀ a, RulePresentation (O a).rules} {U : RuleFamilyTransport P}
  (H : RuleAdmissibility U (variablePredicates (O := O) extra auxAllowed))
  (A : RawRuleRecordTransport (fun a => (O a).rules))
  (objects : ∀ {a b : CommAlgCat.{r} k} (f : a ⟶ b) x, (A.map f).obj x = (U.raw f).onData none x)
  (β : BaseTransport A) (p : EndpointChoice) (a₀ : ModelGroupoid TotalModel.{u})

/-- The variable-word output fiber has the original full groupoid instance. -/
local instance variableFiberIsGroupoid (b : CommAlgCat.{r} k) :
    IsGroupoid ((H.semanticFamily A objects).obj ⟨b⟩) :=
  inferInstanceAs (IsGroupoid (VariableNativeRecords.Adm (J b) (extra b)))

include β in
/-- Fix either actual native endpoint of the independently admissible records
whose source words, fixed declarations and witnesses are chosen per record. -/
abbrev variableEndpointFamily :=
  pointedEndpointRecordFamily (setModelFamily (CommAlgCat.{r} k)) (H.semanticFamily A objects)
    (variableChangeComparison H A objects β) p a₀

/-- Identify the selected endpoint with the coefficient model. In native set
semantics extension along the structure map acts identically on this model. -/
def variableFixedRecord (b : CommAlgCat.{r} k) (c : VariableNativeRecords.Adm (J b) (extra b))
    (α : (p.functor TotalModel).obj ((variableReadout H A objects b).obj c) ≅ a₀) :
    (variableEndpointFamily H A objects β p a₀).obj ⟨b⟩ :=
  ⟨c, ⟨PUnit.unit⟩, α⟩

variable (E : CommAlgCat.{r} k ⥤ Type s) (V : Subfunctor E)
  (ev : FamilyComparison (variableEndpointFamily H A objects β p a₀) (discreteValueFamily E))

/-- Equation (8.1) for the actual variable-word rules. The only coefficient comparison
input is the action on untested primitive diagrams, from which the forgetful family is derived. -/
abbrev variableConditionalFamily :=
  pointedConditionalRecordFamily (setModelFamily (CommAlgCat.{r} k)) (H.semanticFamily A objects)
    (variableChangeComparison H A objects β) p a₀ E V ev

/-- Admit any independent native record satisfying the evaluation condition at its
chosen identification, including records without a generating expression. -/
def variableConditionalRecord (b : CommAlgCat.{r} k) (c : VariableNativeRecords.Adm (J b) (extra b))
    (α : (p.functor TotalModel).obj ((variableReadout H A objects b).obj c) ≅ a₀)
    (mem : ((ev.app b).obj (variableFixedRecord H A objects β p a₀ b c α)).as ∈ V.obj b) :
    (variableConditionalFamily H A objects β p a₀ E V ev).obj ⟨b⟩ :=
  ⟨variableFixedRecord H A objects β p a₀ b c α, ⟨⟨_, mem⟩⟩, Iso.refl _⟩

variable (b : CommAlgCat.{r} k)
  (sound : LocallySound (O b).rules (variablePredicates (O := O) extra auxAllowed b))
  (relations : RelationsSound (P b))

/-- The candidate value retains its original primitive record with its own translation
and decorations, using the very same independent predicates as the conditional family. -/
abbrev evaluatedVariableRecord (x : SyntaxGroupoid (P b)) : VariableNativeRecords.Adm (J b) (extra b) :=
  (evaluationFunctor (P b) (variablePredicates (O := O) extra auxAllowed b) sound relations).obj x

/-- Enter Construction 8.8 directly from a closed candidate and its fixed identification.
All Law and translated preservation proofs come from the evaluation of the same rules. -/
def variableConditionalCandidate (x : SyntaxGroupoid (P b))
    (α : (p.functor TotalModel).obj ((variableReadout H A objects b).obj
      (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x)) ≅ a₀)
    (mem : ((ev.app b).obj (variableFixedRecord H A objects β p a₀ b
      (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x) α)).as ∈ V.obj b) :
    (variableConditionalFamily H A objects β p a₀ E V ev).obj ⟨b⟩ :=
  variableConditionalRecord H A objects β p a₀ E V ev b
    (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x) α mem

/-- Projecting the conditional candidate recovers the whole evaluated raw record,
the chosen endpoint identification and the actual value computed at that identification. -/
theorem variableConditionalCandidate_components (x : SyntaxGroupoid (P b))
    (α : (p.functor TotalModel).obj ((variableReadout H A objects b).obj
      (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x)) ≅ a₀)
    (mem : ((ev.app b).obj (variableFixedRecord H A objects β p a₀ b
      (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x) α)).as ∈ V.obj b) :
    let c := variableConditionalCandidate H A objects β p a₀ E V ev b sound relations x α mem
    c.fst.fst.obj = x.as.as.candidate.eval ∧ c.fst.iso = α ∧
      c.snd.as.val = ((ev.app b).obj (variableFixedRecord H A objects β p a₀ b
        (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x) α)).as :=
  ⟨rfl, rfl, rfl⟩

/-- Reading the state back through both pullbacks, including the original forgetful
comparison, returns exactly the function on each source sort of this evaluated record. -/
theorem variableConditionalCandidate_onSort (x : SyntaxGroupoid (P b))
    (α : (p.functor TotalModel).obj ((variableReadout H A objects b).obj
      (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x)) ≅ a₀)
    (mem : ((ev.app b).obj (variableFixedRecord H A objects β p a₀ b
      (evaluatedVariableRecord (P := P) (O := O) (extra := extra) (auxAllowed := auxAllowed) b sound relations x) α)).as ∈ V.obj b)
    (t : S.signature.SortType) (z : ((VariableNativeRecords.left (J b)).obj x.as.as.candidate.eval).carrier t) :
    let c := variableConditionalCandidate H A objects β p a₀ E V ev b sound relations x α mem
    (((variableChangeComparison H A objects β).app b).obj c.fst.fst).of.hom.fiber.hom.onSort t z =
      (VariableNativeRecords.original (J b) x.as.as.candidate.eval).change.f t z := rfl

/-- Any arrow of the actual conditional fiber still carries the original comparison
of the fixed declarations and witnesses above its primitive endpoint square. -/
def variableConditionalWitnessComparison
    {x y : (variableConditionalFamily H A objects β p a₀ E V ev).obj ⟨b⟩} (γ : x ⟶ y) :=
  VariableNativeRecords.witnessComparison (J b) γ.fst.fst.hom

end SHIGURE.ConstrainedChanges.PrimitiveOutputRules
