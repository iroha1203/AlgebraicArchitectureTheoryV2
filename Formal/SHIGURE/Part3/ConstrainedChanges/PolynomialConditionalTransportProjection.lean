import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialConditionalCandidateEvaluatedTransport

/-! # Components of conditional candidate transport

Corollary 8.9 compares the two orders of transport and recovery on the triples
of Equation (8.1). Projecting through both fibers reads the original record
map, while the outer second projection reads the transported value witness.
-/

namespace SHIGURE.ConstrainedChanges

open CategoryTheory

variable {P P' C C' M M' E E' : Type*}
  [Groupoid P] [Groupoid P'] [Groupoid C] [Groupoid C'] [Category M] [Category M']
  (e : P ≌ C) (e' : P' ≌ C') (K : P ⥤ P') (L : C ⥤ C') (B : M ⥤ M')
  (F : C ⥤ M) (F' : C' ⥤ M')
  (comparison : K ⋙ e'.functor ≅ e.functor ⋙ L) (endpoint : L ⋙ F' ≅ F ⋙ B)
  (a : M) (a' : M') (δ : B.obj a ≅ a')
  (ev : EndpointFiber F a ⥤ Discrete E) (ev' : EndpointFiber F' a' ⥤ Discrete E')
  (q : E → E')
  (nativeEvaluation : endpointFiberMap L B endpoint a a' δ ⋙ ev' ≅
    ev ⋙ Discrete.functor (fun x : E => Discrete.mk (q x)))
  (V : Set E) (V' : Set E') (allowed : ∀ x, x ∈ V → q x ∈ V')
  (x : EvaluatedFiber (candidateEndpointComparison e F a ⋙ ev) V)

/-- Corollary 8.9, record projection of `candidateConditionalComparison_transport`.
For the recovery equivalences of Theorem 8.6 and the transport data of
Construction 8.8, the comparison on records is the prescribed one. -/
theorem candidateConditionalComparison_transport_app_hom_fst_fst :
    ((candidateConditionalComparison_transport e e' K L B F F' comparison endpoint
      a a' δ ev ev' q nativeEvaluation V V' allowed).app x).hom.fst.fst =
      comparison.hom.app x.fst.fst := rfl

/-- Corollary 8.9, value projection of `candidateConditionalComparison_transport`.
The subfunctor condition of Construction 8.8 supplies the witness over `q` on
both routes, so the comparison is the identity at that very witness. -/
theorem candidateConditionalComparison_transport_app_hom_snd :
    ((candidateConditionalComparison_transport e e' K L B F F' comparison endpoint
      a a' δ ev ev' q nativeEvaluation V V' allowed).app x).hom.snd =
      𝟙 (Discrete.mk (⟨q x.snd.as.val, allowed _ x.snd.as.property⟩ : V')) := rfl

end SHIGURE.ConstrainedChanges
