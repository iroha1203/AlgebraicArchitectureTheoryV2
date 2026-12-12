import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRegluedAtShapePins
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedMarkedExecution

/-! # The effective comparison in the indexed marked groupoid

## Implementation notes

For Theorem 8.6 use the original name action on the identity index
arrow. It transports every named pin to itself, even for coincident
ambient sorts. The underlying comparison acts on the entire quotient.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateNativePins

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T : Over (Spec (.of k))}
    (J : OriginalDiagramIndex P S same) (i : I) (A : IndependentMarkedDiagram (P i) T)
    (law : A.OriginalRelations) (U : Scheme.AffineOpenCover.{u,u} T.left)
    (tests : ∀ r, A.OriginalAffineTest (U.f r))

/-- Read the independent objects of Definition 8.5 without choosing a candidate. -/
private abbrev read (j : I) (a : {B : IndependentMarkedDiagram (P j) T // B.OriginalRelations}) := a
/-- Use the original quotient actions of Definition 8.5 for the comparison. -/
private abbrev rows := ofIndependentDiagrams (alignment := same) (read (T := T) (P := P))
/-- The four families of original names required by Definition 8.5. -/
private abbrev pins := independentNamedPins J (read (T := T) (P := P))
/-- The independently given lawful object in Definition 8.5. -/
private abbrev orig : Σ j, {B : IndependentMarkedDiagram (P j) T // B.OriginalRelations} := ⟨i, A, law⟩
/-- The direct descent of the given charts in Theorem 8.6. -/
private abbrev glued : Σ j, {B : IndependentMarkedDiagram (P j) T // B.OriginalRelations} :=
  ⟨i, A.regluedDiagram law U tests, A.regluedDiagram_relations law U tests⟩

/-- For Theorem 8.6 this comparison uses the identity arrow of the given
translation index and the counit at the original charts of Definition 8.5. -/
def regluedComparison :
    Comparison (rows (T := T) (same := same)) J.theory (glued i A law U tests) (orig i A law) where
  index := 𝟙 i
  whole := regluedAtShape (same i) A law U tests
  vertex_base v := by
    rw [J.theory.map_id, Category.comp_id]
    exact regluedAtShape_base (same i) A law U tests v

/-- The marked comparison step of Theorem 8.6 checks all four kinds of
original names using the prescribed frames and sections of Definition 8.5. -/
theorem regluedComparison_pins :
    PreservesNamedPins (rows (T := T) (same := same)) J.theory (pins (T := T) J)
      (regluedComparison J i A law U tests) := by
  intro n v p
  let marks := pins (T := T) J
  change map (Marked.freeModuleSheaf T.left n)
    ((regluedAtShape (same i) A law U tests).hom.app ((Quotient.functor S.NamedRelation).obj v))
    (marks.pin (glued i A law U tests) n v p) =
      marks.pin (orig i A law) n v ((marks.names n v).map (𝟙 i) p)
  rw [(marks.names n v).map_id]
  rcases p with p | p | p | p
  · rcases p with ⟨p, arity⟩
    subst n
    exact regluedAtShape_sharedSource (same i) A law U tests v p
  · rcases p with ⟨p, arity⟩
    subst n
    exact regluedAtShape_sharedTarget (same i) A law U tests v p
  · rcases p with ⟨p, arity⟩
    subst n
    exact regluedAtShape_fixed (same i) A law U tests v p
  · rcases p with ⟨p, arity⟩
    subst n
    exact regluedAtShape_parameter (same i) A law U tests v p

/-- In Theorem 8.6 the original marked diagram and its descent are
isomorphic in the whole groupoid of Definition 8.5 before extra conditions. -/
def regluedMarkedIso :
    letI := independentMarkedGroupoid J (read (T := T) (P := P))
    glued i A law U tests ≅ orig i A law := by
  letI := independentMarkedGroupoid J (read (T := T) (P := P))
  exact asIso (show glued i A law U tests ⟶ orig i A law from
    ⟨regluedComparison J i A law U tests, regluedComparison_pins J i A law U tests⟩)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
