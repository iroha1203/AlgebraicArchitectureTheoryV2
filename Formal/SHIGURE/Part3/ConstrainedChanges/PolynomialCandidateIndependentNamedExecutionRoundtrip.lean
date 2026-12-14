import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentFramedMapRoundtrip
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentAffineExecution

/-! # Recover the original independent Execution from the named affine chart -/

universe u
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations RealizationFamilies
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialCandidatePointPairwise

/-- Given equal source and target models, recover a change from equality of its carrier maps in the
affine round trip of Theorem 8.6. -/
private theorem change_heq {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    {i : Interpretation S.obj T.obj}
    {A A' : SheafPolynomialModel X S.obj m d} {B B' : SheafPolynomialModel X T.obj n e}
    (source : A = A') (target : B = B') (H : SheafPolynomialChange i A B)
    (K : SheafPolynomialChange i A' B') (maps : HEq H.onSort K.onSort) : HEq H K := by
  cases source
  cases target
  cases H
  cases K
  cases eq_of_heq maps
  rfl

/-- Lift agreement of changes over equal models to the corresponding primitive arrows of the total
category in Theorem 8.6. -/
private theorem primitiveEdge_heq {X : Scheme.{u}} {S T : PolynomialTheory.{u}}
    {m : S.obj.signature.SortType → ℕ} {n : T.obj.signature.SortType → ℕ}
    {d : SheafPolynomialDegreeBounds S.obj.signature} {e : SheafPolynomialDegreeBounds T.obj.signature}
    {i : Interpretation S.obj T.obj}
    {A A' : SheafPolynomialModel X S.obj m d} {B B' : SheafPolynomialModel X T.obj n e}
    (source : A = A') (target : B = B') (H : SheafPolynomialChange i A B)
    (K : SheafPolynomialChange i A' B') (maps : HEq H K) :
    HEq (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A B H)
      (boundedSheafPolynomialPrimitiveEdge (S := S) (T := T) i A' B' K) := by
  cases source
  cases target
  cases eq_of_heq maps
  rfl

/-- Use endpoint equalities to compare a transported quiver arrow with its original value in the
generator recovery of Theorem 8.6. -/
private theorem transported_edge_heq {W : Type*} [Quiver W] {a a' b b' : W}
    (source : a = a') (target : b = b') (f : a' ⟶ b') :
    let g : a ⟶ b := Eq.recOn target.symm (Eq.recOn source.symm f)
    HEq g f := by
  cases source
  cases target
  rfl

/-- Combine object equalities and dependent edge equalities to recover the entire generator action
of Definition 8.5. -/
private theorem prefunctor_eq_of_heq {V W : Type*} [Quiver V] [Quiver W] {F G : V ⥤q W}
    (obj : ∀ x, F.obj x = G.obj x)
    (edge : ∀ x y (e : x ⟶ y), HEq (F.map e) (G.map e)) : F = G := by
  apply Prefunctor.ext obj
  intro x y e
  exact eq_of_heq ((edge x y e).trans
    (transported_edge_heq (obj x) (obj y) (G.map e)).symm)

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T)
    (law : A.OriginalRelations) (r : A.affineCover.I₀)

/-- The actual mixed generator, including all primitive preservation, is
restored with its original independent endpoints. -/
theorem affineChartCore_edge (e : P.shape.Edge) :
    HEq ((A.affineChartCore law r).edgeOn (A.affineChartCarriers r) (A.affineFrame r) e)
      (A.affinePulledEdge (A.affineChart r) e) :=
  change_heq (S := polynomialCandidateVertexTheory P e.1) (T := polynomialCandidateVertexTheory P e.2.1)
    (A.affineChartCore_model law r e.1) (A.affineChartCore_model law r e.2.1) _ _
    (heq_of_eq (A.affineChartCore_edge_onSort law r e))

/-- The native generating action of the reconstructed chart. -/
noncomputable def affineChartCoreEdges :
    P.shape.Vertex ⥤q TotalCategory (sheafPolynomialDiagramSemantics (Spec (A.affineCover.X r))) :=
  framedAffineEdges P
    ((A.affineChartCore law r).modelOn (A.affineChartCarriers r) (A.affineFrame r))
    ((A.affineChartCore law r).edgeOn (A.affineChartCarriers r) (A.affineFrame r))

/-- The reconstructed models and original mixed maps give the entire
original quiver action on the same affine test. -/
theorem affineChartCore_originalEdges :
    A.affineChartCoreEdges law r = A.affineOriginalEdges r := by
  apply prefunctor_eq_of_heq
  · intro v
    exact congrArg (fun M =>
      (⟨polynomialCandidateVertexTheory P v, LocallyFreePolynomialModels.ofBounded M⟩ :
        TotalCategory (sheafPolynomialDiagramSemantics (Spec (A.affineCover.X r)))))
      (A.affineChartCore_model law r v)
  · intro v w e
    exact primitiveEdge_heq (S := polynomialCandidateVertexTheory P v) (T := polynomialCandidateVertexTheory P w)
      (A.affineChartCore_model law r v) (A.affineChartCore_model law r w) _ _
      (A.affineChartCore_edge law r ⟨v, w, e⟩)

/-- The same original named relations hold on the reconstructed action. -/
theorem affineChartCore_relations :
    P.shape.RespectsRelations (Paths.lift (A.affineChartCoreEdges law r)) := by
  rw [A.affineChartCore_originalEdges law r]
  exact A.affineOriginalRelations r law

/-- Evaluating the reconstructed chart gives a lawful action of the
entire original Execution. -/
noncomputable def affineChartCoreExecution : P.shape.Execution ⥤
    TotalCategory (sheafPolynomialDiagramSemantics (Spec (A.affineCover.X r))) :=
  P.shape.descend (Paths.lift (A.affineChartCoreEdges law r)) (A.affineChartCore_relations law r)

/-- Use the two relation proofs to pass equality of recovered generator actions to the quotient
execution in Theorem 8.6. -/
private theorem descents_eq {W : Type*} [Category W]
    (F G : P.shape.Vertex ⥤q W) (same : F = G)
    (hF : P.shape.RespectsRelations (Paths.lift F)) (hG : P.shape.RespectsRelations (Paths.lift G)) :
    P.shape.descend (Paths.lift F) hF = P.shape.descend (Paths.lift G) hG := by
  cases same
  rfl

/-- The original independent global Execution, pulled to this affine
test, is the whole reconstructed Execution. -/
noncomputable def affineChartCoreExecution_recovers :
    A.originalExecution law ⋙ nativePolynomialPullback (A.affineCover.f r) ≅
      A.affineChartCoreExecution law r :=
  A.affineOriginalExecutionIso r law ≪≫ eqToIso
    (descents_eq (A.affineOriginalEdges r) (A.affineChartCoreEdges law r)
      (A.affineChartCore_originalEdges law r).symm (A.affineOriginalRelations r law)
      (A.affineChartCore_relations law r))

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndependent.IndependentMarkedDiagram
