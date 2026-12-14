import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramIndexedComparisons
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalPointGlobalRecovery
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateCommonShape

/-! # Whole locally free execution comparisons over the original index -/

universe u v w

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise

variable {k : Type u} [CommRing k] {I : Type u} [Groupoid.{u} I]
  {P : I → PolynomialDiagramSpec k} {Q : FiniteDiagramPresentation.{u}}
  {same : ∀ i, (P i).shape = Q} {X : Scheme.{u}}

/-- The common presentation in Definition 8.5 locates each indexed diagram's vertex theory in the
path quotient. -/
private abbrev executionVertex (v : Q.Vertex) :=
  (Quotient.functor Q.NamedRelation).obj v

/-- The original execution action of each object, with its given theory
at each vertex. Every arrow already acts on the original path quotient. -/
structure Diagrams (O : I → Type w) where
  diagram (i : I) : O i → Q.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics X)
  vertexTheory (i : I) (D : O i) (v : Q.Vertex) :
    ((diagram i D).obj (executionVertex v)).base = theoryAtShape (P i) Q (same i) v

variable {O : I → Type w} (N : Diagrams (X := X) (same := same) O)
  (T : OriginalTheoryIndex P Q same)

/-- Use the given vertex theory equality to type the base square of an indexed comparison in
Definition 8.5. -/
private abbrev vertexTheoryIso (D : Σ i, O i) (v : Q.Vertex) :=
  eqToIso (N.vertexTheory D.1 D.2 v)

/-- The specified index arrow is retained alongside an actual natural
isomorphism on the whole original execution category. -/
structure Comparison (D E : Σ i, O i) where
  index : D.1 ⟶ E.1
  whole : N.diagram D.1 D.2 ≅ N.diagram E.1 E.2
  vertex_base (v : Q.Vertex) :
    (whole.hom.app (executionVertex v)).base ≫ (vertexTheoryIso N E v).hom =
      (vertexTheoryIso N D v).hom ≫ T.map index v

namespace Comparison

variable {N T} {D E F G : Σ i, O i}

/-- The original index arrow and whole natural isomorphism determine the comparison. -/
theorem ext {a b : Comparison N T D E} (hi : a.index = b.index) (hw : a.whole = b.whole) :
    a = b := by
  cases a
  cases b
  cases hi
  cases hw
  rfl

/-- Identity acts on the original index and every path. -/
def refl (D : Σ i, O i) : Comparison N T D D where
  index := 𝟙 D.1
  whole := Iso.refl _
  vertex_base v := by
    change 𝟙 _ ≫ (vertexTheoryIso N D v).hom = (vertexTheoryIso N D v).hom ≫ T.map (𝟙 _) v
    rw [T.map_id, Category.id_comp, Category.comp_id]

/-- The whole composite retains the composite of its original index arrows. -/
def trans (a : Comparison N T D E) (b : Comparison N T E F) : Comparison N T D F where
  index := a.index ≫ b.index
  whole := a.whole ≪≫ b.whole
  vertex_base v := by
    change ((a.whole.hom.app (executionVertex v)).base ≫
      (b.whole.hom.app (executionVertex v)).base) ≫ (vertexTheoryIso N F v).hom =
        (vertexTheoryIso N D v).hom ≫ T.map (a.index ≫ b.index) v
    rw [Category.assoc, b.vertex_base, ← Category.assoc, a.vertex_base, Category.assoc, T.map_comp]

/-- The original inverse acts on the same whole execution diagram in the
opposite direction and lies over the inverse index arrow. -/
def symm (a : Comparison N T D E) : Comparison N T E D where
  index := Groupoid.inv a.index
  whole := a.whole.symm
  vertex_base v := by
    let F := Pseudofunctor.CoGrothendieck.forget (sheafPolynomialDiagramSemantics X)
    let e := F.mapIso (a.whole.app (executionVertex v))
    have hi : T.map a.index v ≫ T.map (Groupoid.inv a.index) v = 𝟙 _ := by
      rw [← T.map_comp, Groupoid.comp_inv, T.map_id]
    apply (cancel_epi e.hom).1
    change e.hom ≫ e.inv ≫ (vertexTheoryIso N D v).hom =
      e.hom ≫ (vertexTheoryIso N E v).hom ≫ T.map (Groupoid.inv a.index) v
    have comm : e.hom ≫ (vertexTheoryIso N E v).hom =
        (vertexTheoryIso N D v).hom ≫ T.map a.index v := a.vertex_base v
    rw [← Category.assoc e.hom e.inv, e.hom_inv_id, Category.id_comp,
      ← Category.assoc e.hom (vertexTheoryIso N E v).hom, comm, Category.assoc, hi, Category.comp_id]

end Comparison

/-- Indexed whole execution comparisons form a groupoid using genuine
natural-isomorphism identities, composition and inverses. -/
def groupoid : Groupoid (Σ i, O i) where
  Hom := Comparison N T
  id := Comparison.refl
  comp := Comparison.trans
  id_comp a := Comparison.ext (Category.id_comp _) (Iso.refl_trans a.whole)
  comp_id a := Comparison.ext (Category.comp_id _) (Iso.trans_refl a.whole)
  assoc a b c := Comparison.ext (Category.assoc a.index b.index c.index)
    (Iso.trans_assoc a.whole b.whole c.whole)
  inv := Comparison.symm
  inv_comp a := Comparison.ext (Groupoid.inv_comp a.index) (Iso.symm_self_id a.whole)
  comp_inv a := Comparison.ext (Groupoid.comp_inv a.index) (Iso.self_symm_id a.whole)

/-- The original descended execution diagram read on the indexed common shape. -/
def diagramAtShape {B : PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    (h : B.shape = S) {Y : Over (Spec (.of k))} {C : FppfCover.{u,v} Y.left}
    (D : RawPairwiseGL B Y C) :
    S.Execution ⥤ TotalCategory (sheafPolynomialDiagramSemantics Y.left) :=
  (PolynomialCandidateCommonShape.executionOfEq h.symm).functor ⋙ D.originalDescendedDiagram

/-- Common-shape reindexing keeps the original vertex theory of the actual
descended chart object. -/
theorem diagramAtShape_vertexTheory {B : PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    (h : B.shape = S) {Y : Over (Spec (.of k))} {C : FppfCover.{u,v} Y.left}
    (D : RawPairwiseGL B Y C) (v : S.Vertex) :
    ((diagramAtShape h D).obj (executionVertex v)).base = theoryAtShape B S h v := by
  cases h
  rfl

/-- Descent objects may use different original fppf covers with a common cover-index universe `v`.
Evaluation uses each object's own chart data and its original quotient of paths. -/
def ofPairedCharts (Y : Over (Spec (.of k))) :
    Diagrams (X := Y.left) (P := P) (same := same)
      (fun i => Σ C : FppfCover.{u,v} Y.left, RawPairwiseGL (P i) Y C) where
  diagram i D := diagramAtShape (same i) D.2
  vertexTheory i D v := diagramAtShape_vertexTheory (same i) D.2 v

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
