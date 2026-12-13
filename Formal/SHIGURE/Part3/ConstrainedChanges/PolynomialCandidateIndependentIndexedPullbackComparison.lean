import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedPullbackExecution

/-! # Pull an arbitrary whole original comparison along the same coefficient map -/

universe u w
noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} {T U : Over (Spec (.of k))} {O : I → Type w}
    (f : U ⟶ T)
    (read : ∀ i, O i → {A : IndependentMarkedDiagram (P i) T // A.OriginalRelations})

/-- The same indexing objects retain the genuinely pulled independent
original data and the pulled named-relation proofs. -/
def pullbackIndependentData (i : I) (D : O i) :
    {A : IndependentMarkedDiagram (P i) U // A.OriginalRelations} :=
  ⟨(read i D).val.pullback f, (read i D).val.pullbackOriginalRelations f (read i D).property⟩

/-- Fix the vertex theory identifications of the given aligned diagrams before coefficient change in
Theorem 8.6. -/
private abbrev originalRows := ofIndependentDiagrams (alignment := same) read
/-- Read the new vertex theory identifications from diagrams pulled along the given coefficient map
in Theorem 8.6. -/
private abbrev pulledRows :=
  ofIndependentDiagrams (alignment := same) (pullbackIndependentData f read)

/-- Use the quotient vertex of the shared presentation to evaluate the theory square after pullback
in Theorem 8.6. -/
private abbrev vertex (v : S.Vertex) := (Quotient.functor S.NamedRelation).obj v
/-- Compare pullback of the original execution with execution of the pulled data using the given
relations in Theorem 8.6. -/
private abbrev coeffIso (D : Σ i, O i) :=
  independentPulledExecutionIso (same D.1) f (read D.1 D.2).val (read D.1 D.2).property

omit [Groupoid I] in
/-- Use the forward component's equality transport to eliminate the target theory cast in the
pullback square of Theorem 8.6. -/
private theorem coeffIso_hom_base (D : Σ i, O i) (v : S.Vertex) :
    ((coeffIso (same := same) f read D).hom.app (vertex v)).base ≫
      eqToHom ((pulledRows (same := same) f read).vertexTheory D.1 D.2 v) =
        eqToHom ((originalRows (same := same) read).vertexTheory D.1 D.2 v) := by
  obtain ⟨h, hh⟩ := independentPulledExecutionIso_component_eqToIso
    (same D.1) f (read D.1 D.2).val (read D.1 D.2).property v
  let π := Pseudofunctor.CoGrothendieck.forget (sheafPolynomialDiagramSemantics U.left)
  have c : π.map ((coeffIso (same := same) f read D).hom.app (vertex v)) =
      π.map (eqToHom h) :=
    congrArg (fun e => π.map e.hom) hh
  change π.map ((coeffIso (same := same) f read D).hom.app (vertex v)) ≫ _ = _
  rw [c, eqToHom_map, eqToHom_trans]

omit [Groupoid I] in
/-- Use the inverse component's equality transport to align the source theory in the pullback square
of Theorem 8.6. -/
private theorem coeffIso_inv_base (D : Σ i, O i) (v : S.Vertex) :
    ((coeffIso (same := same) f read D).inv.app (vertex v)).base ≫
      eqToHom ((originalRows (same := same) read).vertexTheory D.1 D.2 v) =
        eqToHom ((pulledRows (same := same) f read).vertexTheory D.1 D.2 v) := by
  obtain ⟨h, hh⟩ := independentPulledExecutionIso_component_eqToIso
    (same D.1) f (read D.1 D.2).val (read D.1 D.2).property v
  let π := Pseudofunctor.CoGrothendieck.forget (sheafPolynomialDiagramSemantics U.left)
  have c : π.map ((coeffIso (same := same) f read D).inv.app (vertex v)) =
      π.map (eqToHom h.symm) :=
    congrArg (fun e => π.map e.inv) hh
  change π.map ((coeffIso (same := same) f read D).inv.app (vertex v)) ≫ _ = _
  rw [c, eqToHom_map, eqToHom_trans]

variable (J : OriginalTheoryIndex P S same) {D E : Σ i, O i}

/-- Every original comparison is pulled on its entire Execution diagram
and retains its original index arrow and original vertex theory arrows. -/
def pullbackIndependentComparison
    (c : Comparison (originalRows (same := same) read) J D E) :
    Comparison (pulledRows (same := same) f read) J D E where
  index := c.index
  whole := (coeffIso (same := same) f read D).symm ≪≫
    Functor.isoWhiskerRight c.whole (nativePolynomialPullback f.left) ≪≫
    coeffIso (same := same) f read E
  vertex_base v := by
    let a := (coeffIso (same := same) f read D).inv.app (vertex v)
    let b := (coeffIso (same := same) f read E).hom.app (vertex v)
    change (a.base ≫ (c.whole.hom.app (vertex v)).base ≫ b.base) ≫
      eqToHom ((pulledRows (same := same) f read).vertexTheory E.1 E.2 v) =
        eqToHom ((pulledRows (same := same) f read).vertexTheory D.1 D.2 v) ≫ J.map c.index v
    let h := (c.whole.hom.app (vertex v)).base
    let target := eqToHom ((pulledRows (same := same) f read).vertexTheory E.1 E.2 v)
    let oldTarget := eqToHom ((originalRows (same := same) read).vertexTheory E.1 E.2 v)
    let oldSource := eqToHom ((originalRows (same := same) read).vertexTheory D.1 D.2 v)
    let source := eqToHom ((pulledRows (same := same) f read).vertexTheory D.1 D.2 v)
    let i := J.map c.index v
    calc
      (a.base ≫ h ≫ b.base) ≫ target = a.base ≫ h ≫ (b.base ≫ target) := by
        simp only [Category.assoc]
      _ = a.base ≫ h ≫ oldTarget := congrArg (fun k => a.base ≫ h ≫ k) (coeffIso_hom_base f read E v)
      _ = a.base ≫ oldSource ≫ i := congrArg (fun k => a.base ≫ k) (c.vertex_base v)
      _ = (a.base ≫ oldSource) ≫ i := (Category.assoc _ _ _).symm
      _ = source ≫ i := congrArg (fun k => k ≫ i) (coeffIso_inv_base f read D v)

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
