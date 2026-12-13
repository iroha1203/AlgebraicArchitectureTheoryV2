import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialConditionalCandidates

/-! # Lifting comparisons through an equivalence over a fixed endpoint

## Implementation notes

Lift the original arrow before applying any evaluation. The original
triangle follows by the Hom bijection without recomputing vertex data.
-/

noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory CategoryTheory.Limits

/-- Construction 8.8. For a specified identification, every comparison
lifts uniquely along the presentation equivalence of Theorem 8.6. -/
def endpointReadFullyFaithful {X Y M : Type*} [Groupoid X] [Groupoid Y] [Category* M]
    (e : X ≌ Y) (F : Y ⥤ M) (b : M) :
    (candidateEndpointComparison e F b).FullyFaithful where
  preimage {x y} a := ⟨e.fullyFaithfulFunctor.preimage a.fst, a.snd, by
    simpa only [CategoryTheory.Functor.comp_map, CategoryTheory.Functor.FullyFaithful.map_preimage]
      using a.w⟩
  map_preimage a := CategoricalPullback.hom_ext (e.fullyFaithfulFunctor.map_preimage a.fst) rfl
  preimage_map a := CategoricalPullback.hom_ext (e.fullyFaithfulFunctor.preimage_map a.fst) rfl

end SHIGURE.ConstrainedChanges.DiagramLaws
