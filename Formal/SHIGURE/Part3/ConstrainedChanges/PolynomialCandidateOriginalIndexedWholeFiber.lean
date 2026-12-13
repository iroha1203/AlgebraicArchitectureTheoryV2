import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedTheory

/-! # Original whole-comparison fibers at the actual index arrows

## Implementation notes

The index arrow prescribes the theory action at each vertex. The original
comparison and the common-shape comparison have the same native vertex
components and hence the same action on the quotient Execution diagram.
-/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory SchemeDescent PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidatePointPairwise

/-- The original base components commute with both endpoint identifications
when the whole native isomorphism is retained. -/
theorem vertexBase_comm_of_heq {X : Scheme.{u}}
    {A B A' B' : TotalCategory (sheafPolynomialDiagramSemantics X)}
    (a : A = A') (b : B = B') (c : A ≅ B) (d : A' ≅ B') (same : HEq c d) :
    c.hom.base ≫ eqToHom (congrArg (fun t => t.base) b) =
      eqToHom (congrArg (fun t => t.base) a) ≫ d.hom.base := by
  cases a
  cases b
  cases same
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The prescribed translated base arrow has equivalent equations before
and after the two actual vertex alignments. -/
theorem vertexBase_label_iff {C : Type*} [Category* C]
    {A B A' B' U V : C} (a : A = A') (b : B = B') (a' : A = U) (b' : B = V)
    (c : A ⟶ B) (d : A' ⟶ B') (t : U ⟶ V)
    (h : c ≫ eqToHom b = eqToHom a ≫ d) :
    d = eqToHom (a.symm.trans a') ≫ t ≫ eqToHom (b.symm.trans b').symm ↔
      c ≫ eqToHom b' = eqToHom a' ≫ t := by
  cases a
  cases b
  cases a'
  cases b'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [h]

/-- Every common-shape vertex comes from an original vertex. -/
theorem vertexOfEq_surjective {A B : FiniteDiagramPresentation.{u}} (h : A = B) :
    Function.Surjective (vertexOfEq h) := by
  cases h
  exact Function.surjective_id

variable {k : Type u} [CommRing k]

/-- The common-shape action has the same descended model at the corresponding original vertex. -/
theorem diagramAtShape_vertex {B : PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    (h : B.shape = S) {T : Over (Spec (.of k))} {C : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL B T C) (v : B.shape.Vertex) :
    (diagramAtShape h D).obj ((Quotient.functor S.NamedRelation).obj (vertexOfEq h v)) =
      D.originalDescendedDiagram.obj ((Quotient.functor B.shape.NamedRelation).obj v) := by
  cases h
  rfl

variable {I : Type u} [Groupoid.{u} I]
    {P : I → PolynomialDiagramSpec k} {S : FiniteDiagramPresentation.{u}}
    {same : ∀ i, (P i).shape = S} (J : OriginalTheoryIndex P S same)
    {i j : I} (φ : i ⟶ j)
    {T : Over (Spec (.of k))} {C E : FppfCover.{u,u} T.left}
    (D : RawPairwiseGL (P i) T C) (F : RawPairwiseGL (P j) T E)

local notation "shape" => Eq.trans (same i) (Eq.symm (same j))
local notation "ρ" => PolynomialCandidateCommonShape.quiverOfEq shape
local notation "lawD" => D.originalPointLocalLaws
local notation "lawF" => F.originalPointLocalLaws
local notation "hTarget" => polynomialCandidateTargetRelations_of_commonShape shape F.localDiagram lawF

/-- Read the two vertex theory identifications from paired fppf charts on the common shape in
Theorem 8.6. -/
private abbrev diagrams (T : Over (Spec (.of k))) : Diagrams (X := T.left) (P := P) (same := same)
    (fun i => Σ C : FppfCover.{u,u} T.left, RawPairwiseGL (P i) T C) :=
  ofPairedCharts (P := P) (same := same) T

/-- Use the source chart laws to descend the source diagram for the Theorem 8.6 comparison fiber. -/
private abbrev origDiagram := D.localDiagram.descendedDiagram lawD
/-- Use equal shapes and the target chart laws to impose source path relations on the Theorem 8.6
target. -/
private abbrev targetDiagram :=
  PolynomialCandidateGlobalHom.targetDiagram F.localDiagram ρ lawF hTarget

/-- Transport whole isomorphisms along both shape equalities before fixing the Theorem 8.6
translation arrow. -/
private def commonIsoEquiv :
    (origDiagram D ≅ targetDiagram (same := same) (i := i) F) ≃
      (diagramAtShape (same i) D ≅ diagramAtShape (same j) F) :=
  PolynomialCandidateCommonShape.descendedIsoAtCommonShapeEquiv (same i) (same j)
    (origDiagram D) (F.localDiagram.descendedEdges lawF)
    (F.localDiagram.descendedPaths_respectsRelations lawF) hTarget

omit [Groupoid I] in
/-- The common-shape target action has the same model as the restricted target at the matched vertex. -/
theorem targetVertex_original (z : (P i).shape.Vertex) :
    (diagramAtShape (same j) F).obj ((Quotient.functor S.NamedRelation).obj (vertexOfEq (same i) z)) =
      (targetDiagram (same := same) (i := i) F).obj
        ((Quotient.functor (P i).shape.NamedRelation).obj z) := by
  let w := comparedVertex (same := same) (j := j) z
  have align := targetVertexAtCommon (same i) (same j) z
  have here := diagramAtShape_vertex (same j) F w
  change (diagramAtShape (same j) F).obj ((Quotient.functor S.NamedRelation).obj (vertexOfEq (same j) w)) =
    (targetDiagram (same := same) (i := i) F).obj ((Quotient.functor (P i).shape.NamedRelation).obj z) at here
  rw [align] at here
  exact here

/-- The theory component can be checked either on the original source
shape or on the native common shape. The same original index arrow
occurs in both conditions. -/
theorem originalTheoryFiber_commonShape_iff
    (W : origDiagram D ≅ targetDiagram (same := same) (i := i) F) (z : (P i).shape.Vertex) :
    (TotalEndpointIso.ofIso (W.app ((Quotient.functor (P i).shape.NamedRelation).obj z))).theoryIso =
        ObjectProperty.isoMk _ (originalIndexVertexTheoryIso J φ z) ↔
      let v := vertexOfEq (same i) z
      (((commonIsoEquiv (same := same) D F) W).hom.app ((Quotient.functor S.NamedRelation).obj v)).base ≫
          eqToHom ((diagrams (P := P) (same := same) T).vertexTheory j ⟨E, F⟩ v) =
        eqToHom ((diagrams (P := P) (same := same) T).vertexTheory i ⟨C, D⟩ v) ≫ J.map φ v := by
  let v := vertexOfEq (same i) z
  let left := diagramAtShape_vertex (same i) D z
  let right := targetVertex_original (same := same) (i := i) F z
  let rightRelation := F.localDiagram.descendedPaths_respectsRelations lawF
  let W' := (commonIsoEquiv (same := same) D F) W
  let c := W'.app ((Quotient.functor S.NamedRelation).obj v)
  let d := W.app ((Quotient.functor (P i).shape.NamedRelation).obj z)
  have compare : HEq c d :=
    PolynomialCandidateCommonShape.descendedIsoAtCommonShapeEquiv_app (same i) (same j)
      (origDiagram D) (F.localDiagram.descendedEdges lawF) rightRelation hTarget W z
  have glue := vertexBase_comm_of_heq left right c d compare
  let sourceTheory := (diagrams (P := P) (same := same) T).vertexTheory i ⟨C, D⟩ v
  let targetTheory := (diagrams (P := P) (same := same) T).vertexTheory j ⟨E, F⟩ v
  have square := vertexBase_label_iff (congrArg (fun t => t.base) left) (congrArg (fun t => t.base) right)
    sourceTheory targetTheory c.hom.base d.hom.base (J.map φ v) glue
  refine Iff.trans ?_ square
  constructor
  · intro h
    exact congrArg Iso.hom h
  · intro h
    exact Iso.ext h

/-- The original whole Hom fiber, with both descended diagram endpoints
named before specializing the original index label. -/
abbrev OriginalWholeAtIndex :=
  {W : origDiagram D ≅ targetDiagram (same := same) (i := i) F //
    ∀ z : (P i).shape.Vertex, (TotalEndpointIso.ofIso
      (W.app ((Quotient.functor (P i).shape.NamedRelation).obj z))).theoryIso =
        ObjectProperty.isoMk _ (originalIndexVertexTheoryIso J φ z)}

/-- The whole native Hom fiber for the same original index arrow, on
the common shape. -/
abbrev CommonWholeAtIndex :=
    {W : diagramAtShape (same i) D ≅ diagramAtShape (same j) F //
      ∀ v : S.Vertex, (W.hom.app ((Quotient.functor S.NamedRelation).obj v)).base ≫
          eqToHom ((diagrams (P := P) (same := same) T).vertexTheory j ⟨E, F⟩ v) =
        eqToHom ((diagrams (P := P) (same := same) T).vertexTheory i ⟨C, D⟩ v) ≫ J.map φ v}

/-- The independent whole comparisons over the original source shape
have exactly the same Hom fiber as the reindexed native execution. -/
def originalIndexedWholeFiberEquiv :
    OriginalWholeAtIndex J φ D F ≃ CommonWholeAtIndex J φ D F :=
  Equiv.subtypeEquiv (commonIsoEquiv (same := same) D F) (fun W =>
    ⟨fun h v => by
      obtain ⟨z, rfl⟩ := vertexOfEq_surjective (same i) v
      exact (originalTheoryFiber_commonShape_iff J φ D F W z).1 (h z),
    fun h z => (originalTheoryFiber_commonShape_iff J φ D F W z).2 (h (vertexOfEq (same i) z))⟩)

/-- The indexed fiber transport keeps the same complete original vertex
isomorphism on the common shape. -/
theorem originalIndexedWholeFiberEquiv_app
    (W : OriginalWholeAtIndex J φ D F) (z : (P i).shape.Vertex) :
    HEq ((((originalIndexedWholeFiberEquiv J φ D F) W).val).app
      ((Quotient.functor S.NamedRelation).obj (vertexOfEq (same i) z)))
      (W.val.app ((Quotient.functor (P i).shape.NamedRelation).obj z)) :=
  PolynomialCandidateCommonShape.descendedIsoAtCommonShapeEquiv_app (same i) (same j)
    (origDiagram D) (F.localDiagram.descendedEdges lawF)
    (F.localDiagram.descendedPaths_respectsRelations lawF) hTarget W.val z

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
