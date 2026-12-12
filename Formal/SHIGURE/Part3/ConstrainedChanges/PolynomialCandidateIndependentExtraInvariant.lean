import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentExtraTests

/-! # Original comparison invariance for the declared fixed coordinates

## Implementation notes

Definition 8.5 asks for invariance under the admissible comparisons.
For changes of frame of one diagram we distinguish agreement of entries
from realization of the prescribed sections. Requiring invariance for
every common value could impose an extra hypothesis off the prescribed
locus. Only the latter locus is needed for the atlas argument.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    {R : Type u} [CommRing R] {q : Spec (.of R) ⟶ T.left}

/-- The identity on the original pulled diagram compares its two
presentations, with all original geometric marks unchanged. Restrict
the comparison to those reframings that keep the declared scalar entries. -/
def OriginalAffineTest.PreservesCoordinates (fixed : Set P.Coordinate)
    (source target : A.OriginalAffineTest q) : Prop :=
  ∀ i ∈ fixed,
    (OriginalAffineTest.readout A source).coordinates i =
      (OriginalAffineTest.readout A target).coordinates i

/-- The original comparison-invariance hypothesis on re-presentations of
an actual independently given diagram which preserve the fixed entries. -/
def OriginalExtrasInvariant (fixed : Set P.Coordinate) : Prop :=
  ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left)
    (source target : A.OriginalAffineTest q),
    OriginalAffineTest.PreservesCoordinates A fixed source target →
      (OriginalAffineTest.ExtraConditions A source ↔ OriginalAffineTest.ExtraConditions A target)

/-- On the same actual scheme map, two allowed presentations preserve
all the declared coordinate entries because they have the same specified values. -/
theorem allowed_preserves_coordinates (fixed : OriginalExtraCoordinates P T)
    {source target : A.OriginalAffineTest q}
    (a : OriginalAffineTest.Allowed A source fixed) (b : OriginalAffineTest.Allowed A target fixed) :
    OriginalAffineTest.PreservesCoordinates A fixed.labels source target :=
  fun i hi => (a i hi).trans (b i hi).symm

/-- Invariance quantifies over the two presentations that actually realize the
original fixed declaration on their common affine test. -/
def OriginalAllowedExtrasInvariant (fixed : OriginalExtraCoordinates P T) : Prop :=
  ∀ (R : Type u) [CommRing R] (q : Spec (.of R) ⟶ T.left)
    (source target : A.OriginalAffineTest q),
    OriginalAffineTest.Allowed A source fixed → OriginalAffineTest.Allowed A target fixed →
      (OriginalAffineTest.ExtraConditions A source ↔ OriginalAffineTest.ExtraConditions A target)

/-- The coordinate criterion supplies the hypothesis for descent in Theorem 8.6. -/
theorem OriginalExtrasInvariant.allowed {A : IndependentMarkedDiagram P T}
    {fixed : OriginalExtraCoordinates P T} (inv : A.OriginalExtrasInvariant fixed.labels) :
    A.OriginalAllowedExtrasInvariant fixed :=
  fun R _ q x y hx hy => inv R q x y (A.allowed_preserves_coordinates fixed hx hy)

/-- Two allowed frames on the same map detect the same original extra locus. -/
theorem hasOriginalExtrasOn_iff_of_allowed (fixed : OriginalExtraCoordinates P T)
    (inv : A.OriginalAllowedExtrasInvariant fixed) {x y : A.OriginalAffineTest q}
    (hx : OriginalAffineTest.Allowed A x fixed) (hy : OriginalAffineTest.Allowed A y fixed) :
    A.HasOriginalExtrasOn fixed x ↔ A.HasOriginalExtrasOn fixed y :=
  let eq := inv R q x y hx hy
  ⟨fun h => ⟨hy, eq.mp h.2⟩, fun h => ⟨hx, eq.mpr h.2⟩⟩

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
