import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateRealizedAtlasReadout

/-! # Mutual inverses on the framed affine data of Theorem 8.6

## Implementation notes

These are the arrays for the Law, shared, mixed and path equations
with their retained columns. The vertex transition data are the same
on both sides. The independent fixed identifications and extra equations
are separate from this equivalence.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {X : Scheme.{u}} {U : X.AffineOpenCover}

/-- Extensionality lemma for Theorem 8.6. Proof irrelevance reduces the inverse laws for framed
chart cores to equality of their underlying data. -/
private theorem core_eq {R : Type u} [CommRing R] {C B : ExplicitChartCore P R}
    (data : C.data = B.data) : C = B := by
  cases C
  cases B
  cases data
  rfl

/-- Extraction records only the original framed coefficients. -/
theorem FramedNativeAtlas.toExplicit_data (D : FramedNativeAtlas P (affineAtlasCover U))
    (h : ∀ r, D.Shared r) (r : U.I₀) :
    ((D.toExplicit h).core r).data =
      PolynomialCandidateFullObject.rawData P (D.model r) (D.edge r) (D.frame r) (D.param r) := by
  have step : ((D.toExplicit h).core r).data = (D.localNatural r (h r)).readout := rfl
  exact step.trans (PolynomialCandidateFullObject.naturalData_readout (R := U.X r) P
    (D.model r) (D.edge r) (D.frame r) (D.param r) (h r))

/-- The transition datum and chosen frames are preserved definitionally. -/
private theorem replace_core (D : ExplicitAffineAtlas P U)
    (C : ∀ r, ExplicitChartCore P (U.X r)) (same : C = D.core)
    (align : ∀ r v, (C r).modelOn (D.carrier r) (D.frame r) v = (D.vertex v).obj r) :
    ({ D with core := C, model_eq := align } : ExplicitAffineAtlas P U) = D := by
  cases same
  cases D
  rfl

/-- Realization followed by extraction is the identity on the entire
explicit atlas, including the transition data and the frames. -/
theorem ExplicitAffineAtlas.toFramedNative_toExplicit (D : ExplicitAffineAtlas P U) :
    D.toFramedNative.toExplicit D.toFramedNative_shared = D := by
  apply replace_core D (D.toFramedNative.toExplicit D.toFramedNative_shared).core _
    (D.toFramedNative.toExplicit D.toFramedNative_shared).model_eq
  exact funext fun r => core_eq ((D.toFramedNative.toExplicit_data D.toFramedNative_shared r).trans
    (D.toFramedNative_readout r))

/-- The native diagram, frames and retained sections determine the framed data. -/
private theorem native_eq {D E : FramedNativeAtlas P (affineAtlasCover U)}
    (native : D.native = E.native) (frame : HEq D.frame E.frame) (param : HEq D.param E.param) : D = E := by
  cases D
  cases E
  cases native
  cases eq_of_heq frame
  cases eq_of_heq param
  rfl

/-- All retained columns in the readout decode to the original sections. -/
theorem FramedNativeAtlas.toExplicit_toFramedNative (D : FramedNativeAtlas P (affineAtlasCover U))
    (h : ∀ r, D.Shared r) : (D.toExplicit h).toFramedNative = D := by
  refine native_eq (D.nativeDiagram_readback h) HEq.rfl (heq_of_eq ?_)
  funext r p
  let B := D.toExplicit h
  refine (B.core r).parameterOn_recovers_section (B.carrier r) (B.frame r) p (D.param r p) ?_
  intro i
  exact congrArg (fun x : P.RawData (U.X r) => x.parameters p i) (D.toExplicit_data h r)

/-- The chart realization and actual framed readout are inverse before
the mixed overlap condition is imposed. -/
def framedAffineAtlasEquiv (P : PolynomialDiagramSpec k) (U : X.AffineOpenCover) :
    ExplicitAffineAtlas P U ≃ {D : FramedNativeAtlas P (affineAtlasCover U) // ∀ r, D.Shared r} where
  toFun D := ⟨D.toFramedNative, D.toFramedNative_shared⟩
  invFun D := D.val.toExplicit D.property
  left_inv D := D.toFramedNative_toExplicit
  right_inv D := Subtype.ext (D.val.toExplicit_toFramedNative D.property)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent
