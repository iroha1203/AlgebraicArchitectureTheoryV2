import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackComparison

/-! # Object transports of the original whole comparisons under coefficient change -/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))} {O : I → Type w}
    (J : OriginalTheoryIndex P S same)

/-- Use the quotient vertex to evaluate the component induced by diagram equality before coefficient
change in Theorem 8.6. -/
private abbrev vertex (v : S.Vertex) := (Quotient.functor S.NamedRelation).obj v

/-- When two objects have the same indexed original execution, its
identity defines a comparison across these objects over the identity index. -/
def Comparison.ofDiagramEq {X : Scheme.{u}} (N : Diagrams (X := X) (same := same) O)
    {i : I} {D E : O i} (h : N.diagram i D = N.diagram i E) :
    Comparison N J ⟨i, D⟩ ⟨i, E⟩ where
  index := 𝟙 i
  whole := eqToIso h
  vertex_base v := by
    let π := Pseudofunctor.CoGrothendieck.forget (sheafPolynomialDiagramSemantics X)
    change π.map ((eqToHom h).app (vertex v)) ≫ eqToHom (N.vertexTheory i E v) =
      eqToHom (N.vertexTheory i D v) ≫ J.map (𝟙 i) v
    rw [eqToHom_app, eqToHom_map, eqToHom_trans, J.map_id, Category.comp_id]

/-- Read the component of the common original execution's identity comparison. -/
theorem Comparison.ofDiagramEq_hom_app {X : Scheme.{u}} (N : Diagrams (X := X) (same := same) O)
    {i : I} {D E : O i} (h : N.diagram i D = N.diagram i E) (z : S.Execution) :
    (Comparison.ofDiagramEq J N h).whole.hom.app z = eqToHom (Functor.congr_obj h z) :=
  eqToHom_app h z

variable (f : U ⟶ T)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})
    {D E : Σ i, O i}

/-- Use the aligned readings to state when an original comparison component comes from object
equality in Theorem 8.6. -/
private abbrev originalRows := ofIndependentDiagrams (alignment := same) read
/-- Locate the corresponding object equality among diagrams read after the coefficient change of
Theorem 8.6. -/
private abbrev pulledRows :=
  ofIndependentDiagrams (alignment := same) (pullbackIndependentData f read)
/-- Use the execution isomorphisms at both endpoints to transport a component induced by equality
under Theorem 8.6. -/
private abbrev coeffIso (D : Σ i, O i) :=
  independentPulledExecutionIso (same D.1) f (read D.1 D.2).val (read D.1 D.2).property

/-- A vertex map which is an object transport stays an object transport
under the actual conjugated coefficient comparison. -/
theorem pullbackIndependentComparison_hom_app_eqToHom
    (c : Comparison (originalRows (same := same) read) J D E) (v : S.Vertex)
    (e : ((originalRows (same := same) read).diagram D.1 D.2).obj (vertex v) =
      ((originalRows (same := same) read).diagram E.1 E.2).obj (vertex v))
    (h : c.whole.hom.app (vertex v) = eqToHom e) :
    ∃ e' : ((pulledRows (same := same) f read).diagram D.1 D.2).obj (vertex v) =
        ((pulledRows (same := same) f read).diagram E.1 E.2).obj (vertex v),
      (pullbackIndependentComparison f read J c).whole.hom.app (vertex v) = eqToHom e' := by
  obtain ⟨a, ha⟩ := independentPulledExecutionIso_component_eqToIso
    (same D.1) f (read D.1 D.2).val (read D.1 D.2).property v
  obtain ⟨b, hb⟩ := independentPulledExecutionIso_component_eqToIso
    (same E.1) f (read E.1 E.2).val (read E.1 E.2).property v
  refine ⟨a.symm.trans ((congrArg (nativePolynomialPullback f.left).obj e).trans b), ?_⟩
  change ((coeffIso (same := same) f read D).app (vertex v)).inv ≫
      (nativePolynomialPullback f.left).map (c.whole.hom.app (vertex v)) ≫
      ((coeffIso (same := same) f read E).app (vertex v)).hom = _
  rw [ha, hb, h, eqToIso.inv, eqToIso.hom, eqToHom_map, eqToHom_trans, eqToHom_trans]

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
