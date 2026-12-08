import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentMarkedDiagram

/-!
# Marked charts of an independently specified original diagram

## Implementation notes

Pull back the original vertices, edges, fixed isomorphisms and parameter sections along the
chosen common cover. Reading coordinates from new equivalent models would need extra comparisons
to identify the coefficients with those of the given diagram.
-/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates
open PolynomialCandidatePointPairwise PolynomialCandidatePointPairwise.RawPairwiseGL

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)

/-- All original vertices use a single actual affine cover of the base. -/
noncomputable abbrev affineCover := independentAffineFrameCover P A.model

variable (r : A.affineCover.I₀)

/-- A shared frame pulls back from its independent original global mark.
On other sorts the common affine cover supplies the local frame. -/
noncomputable def affineFrame (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (Spec (A.affineCover.X r)) (P.rank z s) ≅ ((A.model z).pullback (A.affineCover.f r)).str.carrier s := by
  classical
  exact if h : IsOriginalSharedSort P z s then pullFreeFrame (A.affineCover.f r) (A.sharedFrame z s h)
    else independentAffineFrame P A.model r z s

/-- At the original shared sorts the chart uses the actual marked frame,
including when the sort has several named source or target occurrences. -/
theorem affineFrame_shared (z : P.shape.Vertex) (s : (P.signature z).SortType)
    (h : IsOriginalSharedSort P z s) :
    A.affineFrame r z s = pullFreeFrame (A.affineCover.f r) (A.sharedFrame z s h) := by
  classical
  simp only [affineFrame, dif_pos h]

/-- An affine chart of the same original independent diagram, together with
its actual carrier frames and their prescribed behavior on shared sorts. -/
structure FramedAffineChart where
  ring : CommRingCat.{u}
  map : Spec ring ⟶ T.left
  frame (z : P.shape.Vertex) (s : (P.signature z).SortType) :
    Marked.freeModuleSheaf (Spec ring) (P.rank z s) ≅ ((A.model z).pullback map).str.carrier s
  frame_shared (z : P.shape.Vertex) (s : (P.signature z).SortType)
      (h : IsOriginalSharedSort P z s) : frame z s = pullFreeFrame map (A.sharedFrame z s h)

/-- Read the chosen simultaneous affine cover as framed charts. The same
chart operations also apply to a specified original affine presentation. -/
noncomputable def affineChart : A.FramedAffineChart where
  ring := A.affineCover.X r
  map := A.affineCover.f r
  frame := A.affineFrame r
  frame_shared := A.affineFrame_shared r

variable (c : A.FramedAffineChart)

/-- The original model on the base is pulled to the specified affine chart. -/
noncomputable abbrev affinePulledModel (z : P.shape.Vertex) := (A.model z).pullback c.map

attribute [local instance] independentFixedRelEmpty independentFixedPartialEmpty

/-- The chart carries the whole pulled original fixed identification. -/
noncomputable def affineFixedMark (f : P.FixedBlock) :
    SheafPolynomialEndpointIso ((P.fixedNames f).val.toInterpretation (T := P.theory (P.fixedVertex f)))
      ((originalFixedSource P T f).pullback (c.map))
      (A.affinePulledModel c (P.fixedVertex f)) :=
  (A.fixedMark f).pullback (c.map)

/-- The original parameter is pulled along the same cover map and its
specified free source line comparison. -/
noncomputable def affineParameter (p : P.Parameter) :
    Marked.freeModuleSheaf (Spec c.ring) 1 ⟶
      (A.affinePulledModel c (P.parameterVertex p)).str.carrier (P.parameterSort p) :=
  (freeModuleSheafPullbackIso (c.map) 1).inv ≫
    (Scheme.Modules.pullback (c.map)).map (A.parameter p)

/-- The local primitive arrow retains the independent original H at every
generator, with no assumption that H is invertible. -/
noncomputable abbrev affinePulledEdge (e : P.shape.Edge) := (A.edge e).pullback (c.map)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
