import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackComponent
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndexedNamedPinTransport

/-! # A differing original named value refutes preservation under actual coefficient pullback -/

universe u w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalDiagramIndex P S same) (f : U ⟶ T)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
    {i : I} {D E : O i}

/-- Locate the quotient vertex used to test preservation of a name under an identity-index
comparison in Definition 8.5. -/
private abbrev atVertex (v : S.Vertex) := (Quotient.functor S.NamedRelation).obj v

/-- Keep the original aligned readings to specify the component whose equality transport survives
pullback in Theorem 8.6. -/
private abbrev originalRows := ofIndependentDiagrams (alignment := same) read

/-- Use the new readings to test the pulled comparison against the named equations of Definition
8.5. -/
private abbrev pulledRows :=
  ofIndependentDiagrams (alignment := same) (pullbackIndependentData f read)

/-- Read both pin values after coefficient change so a mismatch there witnesses failure of
preservation in Definition 8.5. -/
private abbrev pulledPins := independentNamedPins J (pullbackIndependentData f read)

/-- If the original comparison is an object transport at a vertex over the
identity index, then different actual pulled values of one original name at
that vertex refute preservation by the whole coefficient pullback. -/
theorem not_preservesNamedPins_pullback_of_component_eqToHom
    (c : Comparison (originalRows (same := same) read) J.theory ⟨i, D⟩ ⟨i, E⟩)
    (hi : c.index = 𝟙 i) (v : S.Vertex)
    (e : ((originalRows (same := same) read).diagram i D).obj (atVertex v) =
      ((originalRows (same := same) read).diagram i E).obj (atVertex v))
    (h : c.whole.hom.app (atVertex v) = eqToHom e)
    (n : ℕ) (p : ((pulledPins J f read).names n v).obj i)
    (hp : ¬ HEq ((pulledPins J f read).pin ⟨i, D⟩ n v p)
      ((pulledPins J f read).pin ⟨i, E⟩ n v p)) :
    ¬ PreservesNamedPins (pulledRows (same := same) f read) J.theory (pulledPins J f read)
      (pullbackIndependentComparison f read J.theory c) := by
  intro preserves
  obtain ⟨e', h'⟩ := pullbackIndependentComparison_hom_app_eqToHom
    (D := ⟨i, D⟩) (E := ⟨i, E⟩) J.theory f read c v e h
  exact hp (PreservesNamedPins.pin_heq_of_component_eqToHom
    (N := pulledRows (same := same) f read) (J := J.theory) (marks := pulledPins J f read)
    (i := i) (D := D) (E := E) (c := pullbackIndependentComparison f read J.theory c)
    preserves hi n v p e' h')

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
