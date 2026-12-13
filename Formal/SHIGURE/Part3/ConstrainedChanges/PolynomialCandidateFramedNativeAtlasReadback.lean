import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateFramedNativeAtlasCore

/-! # Recover the very same local models and mixed maps from the actual chart arrays -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates

/-- Given equal endpoint models, reduce recovery of a dependent change in Theorem 8.6 to recovery of
its carrier maps. -/
private theorem change_heq {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    {i : Interpretation S.obj T.obj}
    {A A' : SheafPolynomialModel X S.obj m d} {B B' : SheafPolynomialModel X T.obj n e}
    (source : A = A') (target : B = B') (H : SheafPolynomialChange i A B)
    (K : SheafPolynomialChange i A' B') (maps : HEq H.onSort K.onSort) : HEq H K := by
  cases source
  cases target
  exact heq_of_eq (SheafPolynomialChange.ext (eq_of_heq maps))

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k} {X : Scheme.{u}}
    {U : X.AffineOpenCover} (D : FramedNativeAtlas P (affineAtlasCover U))
    (shared : ∀ r, D.Shared r)

/-- The actual original local primitive models and mixed maps determine
an explicit affine atlas without any assumption of mixed gluing. -/
noncomputable def toExplicit : ExplicitAffineAtlas P U where
  core r := D.localCore r (shared r)
  vertex := D.native.vertex
  frame := D.frame
  model_eq r := D.localCore_model r (shared r)

/-- Use the shared chart equations and the framed carrier readout to recover the given mixed edge in
Theorem 8.6. -/
private theorem edge_readback (r : U.I₀) (e : P.shape.Edge) :
    (D.toExplicit shared).edge r e = D.native.edge e r := by
  let C := D.localCore r (shared r)
  let M := D.model r
  let H := D.edge r
  let F := D.frame r
  let E := fun v s => (M v).str.carrier s
  have h := C.edgeOn_recovers_carriers E F (D.localNatural r (shared r))
    (D.localCore_natural r (shared r)) e (H e).onSort
    (specFreeChartChangeEquiv_carriers (R := U.X r) (S := P.theory e.1) (T := P.theory e.2.1)
      (m := P.rank e.1) (n := P.rank e.2.1) (P.degree e.1) (P.degree e.2.1)
      (M e.1) (M e.2.1) (F e.1) (F e.2.1) (P.interpretation e) (H e))
  have same := change_heq (S := polynomialCandidateVertexTheory P e.1) (T := polynomialCandidateVertexTheory P e.2.1)
    (D.localCore_model r (shared r) e.1) (D.localCore_model r (shared r) e.2.1) _ _ (heq_of_eq h)
  exact eq_of_heq ((cast_heq _ _).trans same)

/-- Use equality of the full edge families to recover the original local diagram with its existing
vertex data in Theorem 8.6. -/
private theorem replaceEdges {X : Scheme.{u}} {cover : FppfCover.{u,u} X}
    (H : PolynomialCandidateLocalDiagram P cover)
    (e : ∀ (i : P.shape.Edge) (r : cover.I₀),
      SheafPolynomialChange (P.interpretation i) ((H.vertex i.1).obj r) ((H.vertex i.2.1).obj r))
    (same : e = H.edge) : ({ H with edge := e } : PolynomialCandidateLocalDiagram P cover) = H := by
  cases same
  cases H
  rfl

/-- Decoding recovers exactly the actually supplied original local models,
the actual mixed generators, and the original transition data. -/
theorem nativeDiagram_readback : (D.toExplicit shared).nativeDiagram = D.native :=
  replaceEdges D.native _ (by funext e r; exact edge_readback D shared r e)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.FramedNativeAtlas
