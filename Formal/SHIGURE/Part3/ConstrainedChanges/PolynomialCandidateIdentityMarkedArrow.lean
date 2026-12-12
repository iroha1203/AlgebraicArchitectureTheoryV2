import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedPullbackFunctor

/-! # Realizing a vertical comparison in the independent marked groupoid

## Implementation notes

Keep the original identity translation. Its action on the name
functors is the identity even when the translation action is not faithful.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U V : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same)
    (i : I)
local notation "read" => readIndependentLawfulObjects (P := P) T
local notation "rows" => ofIndependentDiagrams (alignment := same) read
local notation "pins" => independentNamedPins J read

/-- For Theorem 8.6 a whole comparison over the original theories
which preserves the pins of Definition 8.5 gives a marked arrow
with identity translation and the specified whole component. -/
def identityMarkedArrow (A B : IndependentLawfulObjects (P := P) T i)
    (e : (rows).diagram i A ≅ (rows).diagram i B)
    (vertical : ∀ v : S.Vertex, ∃ h, (e.hom.app ((Quotient.functor S.NamedRelation).obj v)).base = eqToHom h)
    (preserved : ∀ (n : ℕ) (v : S.Vertex) (p : ((pins).names n v).obj i),
      map (Marked.freeModuleSheaf T.left n) (e.hom.app ((Quotient.functor S.NamedRelation).obj v))
        ((pins).pin ⟨i, A⟩ n v p) = (pins).pin ⟨i, B⟩ n v p) :
    letI := independentLawfulGroupoid J T
    (⟨i, A⟩ : Σ j, IndependentLawfulObjects (P := P) T j) ⟶ ⟨i, B⟩ := by
  let c : Comparison rows J.theory ⟨i, A⟩ ⟨i, B⟩ := {
    index := 𝟙 i
    whole := e
    vertex_base := fun v => by
      obtain ⟨h, hv⟩ := vertical v
      change (e.hom.app ((Quotient.functor S.NamedRelation).obj v)).base ≫
        eqToHom ((rows).vertexTheory i B v) = eqToHom ((rows).vertexTheory i A v) ≫ J.theory.map (𝟙 i) v
      rw [hv, J.theory.map_id, Category.comp_id, eqToHom_trans] }
  refine ⟨c, ?_⟩
  intro n v p
  have hn : ((pins).names n v).map (𝟙 i) p = p := congrFun (((pins).names n v).map_id i) p
  exact (preserved n v p).trans (congrArg ((pins).pin ⟨i, B⟩ n v) hn.symm)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
