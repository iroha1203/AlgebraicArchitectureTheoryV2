import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalCandidateEndpointTransport
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalEvaluatedRecoveryOver

/-! # Candidate evaluation commutes with transport of the original conditional record

## Implementation notes

The comparison for the evaluation is induced by the endpoint
cell and the naturality of the given evaluation on records.
-/

noncomputable section

namespace SHIGURE.ConstrainedChanges

open CategoryTheory CategoryTheory.Limits PolynomialCandidateIndexedExecution

variable {P P' C C' M M' E E' : Type*}
  [Groupoid P] [Groupoid P'] [Groupoid C] [Groupoid C'] [Category M] [Category M']
  (e : P ≌ C) (e' : P' ≌ C') (K : P ⥤ P') (L : C ⥤ C') (B : M ⥤ M')
  (F : C ⥤ M) (F' : C' ⥤ M')
  (comparison : K ⋙ e'.functor ≅ e.functor ⋙ L) (endpoint : L ⋙ F' ≅ F ⋙ B)
  (a : M) (a' : M') (δ : B.obj a ≅ a')
  (ev : EndpointFiber F a ⥤ Discrete E) (ev' : EndpointFiber F' a' ⥤ Discrete E')
  (q : E → E')

local notation "nativeTransport" => endpointFiberMap L B endpoint a a' δ
local notation "candidateCell" => candidateEndpointTransportCell e e' K L B F F' comparison endpoint
local notation "candidateTransport" => endpointFiberMap K B candidateCell a a' δ
local notation "readSource" => candidateEndpointComparison e F a
local notation "readTarget" => candidateEndpointComparison e' F' a'
local notation "mapValue" => Discrete.functor (fun x : E => Discrete.mk (q x))

variable (nativeEvaluation : endpointFiberMap L B endpoint a a' δ ⋙ ev' ≅
  ev ⋙ Discrete.functor (fun x : E => Discrete.mk (q x)))

/-- The original value square supplies candidate evaluation transport by
whiskering the comparison which already retains the same original α. -/
def candidateTransportEvaluation :
    candidateTransport ⋙ (readTarget ⋙ ev') ≅ (readSource ⋙ ev) ⋙ mapValue :=
  (Functor.associator candidateTransport readTarget ev').symm ≪≫
    Functor.isoWhiskerRight (candidateEndpointComparison_transport e e' K L B F F'
      comparison endpoint a a' δ) ev' ≪≫
    Functor.associator readSource nativeTransport ev' ≪≫
    Functor.isoWhiskerLeft readSource nativeEvaluation ≪≫
    (Functor.associator readSource ev mapValue).symm

variable (V : Set E) (V' : Set E') (allowed : ∀ x, x ∈ V → q x ∈ V')

/-- The conditional comparison is natural under each original transport
square. The entire original record follows the fixed-endpoint mate,
and both routes carry the same allowed value witness. -/
def candidateConditionalComparison_transport :
    conditionalFiberMap K B candidateCell a a' δ q V V' allowed (readSource ⋙ ev) (readTarget ⋙ ev')
        (candidateTransportEvaluation e e' K L B F F' comparison endpoint a a' δ ev ev' q nativeEvaluation) ⋙
      (evaluatedRecoveryOver e' F' a' ev' V').val.functor ≅
    (evaluatedRecoveryOver e F a ev V).val.functor ⋙
      conditionalFiberMap L B endpoint a a' δ q V V' allowed ev ev' nativeEvaluation :=
  NatIso.ofComponents (fun x =>
    CategoricalPullback.mkIso
      ((candidateEndpointComparison_transport e e' K L B F F' comparison endpoint a a' δ).app x.fst)
      (Iso.refl _) (Subsingleton.elim _ _)) (by
    intro x y f
    apply CategoricalPullback.hom_ext
    · exact (candidateEndpointComparison_transport e e' K L B F F' comparison endpoint a a' δ).hom.naturality f.fst
    · apply Subsingleton.elim)

end SHIGURE.ConstrainedChanges
