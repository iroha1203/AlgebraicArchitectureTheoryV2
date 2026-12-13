import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalRestrictedEndpointWord
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalWordSolutionMap
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEvaluatedRecoveryOver

/-! # Evaluation with the original supported witness

## Implementation notes

Use the naturality of the original evaluation only on the specified
supported domain. The target comparison is the candidate equivalence
of Corollary 8.9, including its prescribed first projection.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits

variable {A P C M : Type*} [Groupoid A] [Groupoid P] [Groupoid C] [Category M]
  (e : P ≌ C) {F : C ⥤ M} {a : M} (S : A ⥤ EndpointFiber F a)

local notation "records" => (S ⋙ CategoricalPullback.π₁ _ _)
local notation "forgetW" => CategoricalPullback.π₂ e.functor records

variable {P' C' M' : Type*} [Groupoid P'] [Groupoid C'] [Category M']
  (e' : P' ≌ C') (K : P ⥤ P') (L : C ⥤ C')
  (q : K ⋙ e'.functor ≅ e.functor ⋙ L)
  {F' : C' ⥤ M'} {b : M'} (R : A ⥤ EndpointFiber F' b)
  (read : R ⋙ CategoricalPullback.π₁ _ _ = S ⋙ CategoricalPullback.π₁ _ _ ⋙ L)

local notation "target" => (forgetW ⋙ R)

open PolynomialCandidateIndexedExecution

variable {Z Z' : Type*} (ev : EndpointFiber F a ⥤ Discrete Z)
    (ev' : EndpointFiber F' b ⥤ Discrete Z')
    (r : Z → Z') (V : Set Z) (V' : Set Z') (keep : ∀ x, x ∈ V → r x ∈ V')
    (natural : R ⋙ ev' ≅ (S ⋙ ev) ⋙ Discrete.functor (fun x : Z => Discrete.mk (r x)))
local notation "source" => (forgetW ⋙ S ⋙ ev)
local notation "X" => restrictedEndpointWord e S e' K L q R read
local notation "κ" => restrictedEndpointWordComparison e S e' K L q R read
local notation "value" => Discrete.functor (fun x : Z => Discrete.mk (r x))
local notation "witness" => Discrete.functor (fun x : V => Discrete.mk
  (Subtype.mk (r (Subtype.val x)) (keep (Subtype.val x) (Subtype.property x)) : V'))
local notation "square" => Functor.isoWhiskerLeft forgetW natural
local notation "compare" => candidateEndpointComparison e' F' b

/-- Corollary 8.9. Restrict each presented solution through the
specified syntax functor, transporting the value by the given map. -/
def restrictedWordSolution :
    EvaluatedFiber source V ⥤ EvaluatedFiber (compare ⋙ ev') V' :=
  wordSolutionMap source ev' r V V' keep compare X target κ square

/-- The syntax and independent restrictions commute with
the full equivalence on the target solutions of (8.1). -/
def restrictedWordSolutionComparison :
    restrictedWordSolution e S e' K L q R read ev ev' r V V' keep natural ⋙
        (evaluatedRecoveryOver e' F' b ev' V').val.functor ≅
      (pullbackMap target value witness square (Iso.refl _) :
        EvaluatedFiber source V ⥤ EvaluatedFiber ev' V') :=
  wordSolutionComparison source ev' r V V' keep compare X target κ square

end SHIGURE.ConstrainedChanges
