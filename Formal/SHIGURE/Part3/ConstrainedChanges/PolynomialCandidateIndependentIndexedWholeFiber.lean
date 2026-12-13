import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentIndexedExecution
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateIndependentOriginalWholeHom
import Formal.SHIGURE.Part3.ConstrainedChanges.PolynomialCandidateOriginalIndexedWholeFiber

/-! # The same original independent comparison at a specified index arrow -/

universe u

noncomputable section

namespace SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution

open AlgebraicGeometry CategoryTheory PolynomialRealizations
open SemanticChanges SemanticChanges.CompletionCandidates PolynomialIndexedOriginalDiagrams
open PolynomialCandidateIndependent PolynomialCandidateCommonShape

variable {k : Type u} [CommRing k] {P : PolynomialDiagramSpec k}
    {S : FiniteDiagramPresentation.{u}} (same : P.shape = S)
    {T : Over (Spec (.of k))} (A : IndependentMarkedDiagram P T) (law : A.OriginalRelations)

/-- The reindexed independent source reads its actual original vertex. -/
theorem independentDiagramAtShape_vertex (z : P.shape.Vertex) :
    (independentDiagramAtShape same A law).obj ((Quotient.functor S.NamedRelation).obj (vertexOfEq same z)) =
      (A.originalExecution law).obj ((Quotient.functor P.shape.NamedRelation).obj z) := by
  cases same
  rfl

variable {I : Type u} [Groupoid.{u} I]
    {D : I → PolynomialDiagramSpec k} {alignment : ∀ i, (D i).shape = S}
    (J : OriginalTheoryIndex D S alignment) {i j : I} (φ : i ⟶ j)
    (M : IndependentMarkedDiagram (D i) T) (N : IndependentMarkedDiagram (D j) T)
    (lm : M.OriginalRelations) (ln : N.OriginalRelations)

local notation "sameShape" => Eq.trans (alignment i) (Eq.symm (alignment j))
local notation "rho" => PolynomialCandidateCommonShape.quiverOfEq sameShape

omit [Groupoid I] in
/-- The target named relations stay the original relation proof after
transport along the actual common-shape equality. -/
theorem independentIndexedTargetRelations (ln : N.OriginalRelations) : OriginalRestrictedRelations N rho :=
  respectsRelations_quiverOfEq sameShape N.originalEdges ln

/-- Restrict the lawful target execution along the aligned shape to compare it with the source
execution in Definition 8.5. -/
private abbrev target (ln : N.OriginalRelations) :=
  originalRestrictedExecution N rho (independentIndexedTargetRelations (alignment := alignment) (i := i) N ln)

/-- Use both shape identifications to convert original whole isomorphisms into comparisons on the
common shape in Theorem 8.6. -/
private def commonIso :
    (M.originalExecution lm ≅ target (alignment := alignment) (i := i) N ln) ≃
      (independentDiagramAtShape (alignment i) M lm ≅ independentDiagramAtShape (alignment j) N ln) :=
  descendedIsoAtCommonShapeEquiv (alignment i) (alignment j) (M.originalExecution lm) N.originalEdges ln
    (independentIndexedTargetRelations (alignment := alignment) (i := i) N ln)

omit [Groupoid I] in
/-- The target reindexed through the common shape reads its actual
original target vertex on the source shape. -/
theorem independentTargetVertex (z : (D i).shape.Vertex) :
    (independentDiagramAtShape (alignment j) N ln).obj ((Quotient.functor S.NamedRelation).obj
      (vertexOfEq (alignment i) z)) = (target (alignment := alignment) (i := i) N ln).obj
        ((Quotient.functor (D i).shape.NamedRelation).obj z) := by
  let w := comparedVertex (same := alignment) (j := j) z
  have same := targetVertexAtCommon (alignment i) (alignment j) z
  have read := independentDiagramAtShape_vertex (alignment j) N ln w
  change (independentDiagramAtShape (alignment j) N ln).obj
    ((Quotient.functor S.NamedRelation).obj (vertexOfEq (alignment j) w)) =
      (target (alignment := alignment) (i := i) N ln).obj
        ((Quotient.functor (D i).shape.NamedRelation).obj z) at read
  rw [same] at read
  exact read

/-- At an aligned vertex, match the prescribed theory isomorphism of Definition 8.5 with the base
square on the common diagram. -/
private theorem label_iff (W : M.originalExecution lm ≅ target (alignment := alignment) (i := i) N ln)
    (z : (D i).shape.Vertex) :
    (TotalEndpointIso.ofIso (W.app ((Quotient.functor (D i).shape.NamedRelation).obj z))).theoryIso =
      ObjectProperty.isoMk _ (originalIndexVertexTheoryIso J φ z) ↔
      let v := vertexOfEq (alignment i) z
      (((commonIso (alignment := alignment) M N lm ln) W).hom.app
        ((Quotient.functor S.NamedRelation).obj v)).base ≫
          eqToHom (independentDiagramAtShape_vertexTheory (alignment j) N ln v) =
        eqToHom (independentDiagramAtShape_vertexTheory (alignment i) M lm v) ≫ J.map φ v := by
  let v := vertexOfEq (alignment i) z
  let left := independentDiagramAtShape_vertex (alignment i) M lm z
  let right := independentTargetVertex (alignment := alignment) (i := i) N ln z
  let c := ((commonIso (alignment := alignment) M N lm ln) W).app ((Quotient.functor S.NamedRelation).obj v)
  let d := W.app ((Quotient.functor (D i).shape.NamedRelation).obj z)
  have compared : HEq c d :=
    descendedIsoAtCommonShapeEquiv_app (alignment i) (alignment j) (M.originalExecution lm) N.originalEdges ln
      (independentIndexedTargetRelations (alignment := alignment) (i := i) N ln) W z
  let leftLabel := independentDiagramAtShape_vertexTheory (alignment i) M lm v
  let rightLabel := independentDiagramAtShape_vertexTheory (alignment j) N ln v
  have square := vertexBase_label_iff (congrArg (fun x => x.base) left) (congrArg (fun x => x.base) right)
    leftLabel rightLabel c.hom.base d.hom.base (J.map φ v) (vertexBase_comm_of_heq left right c d compared)
  refine Iff.trans ?_ square
  constructor
  · intro h
    exact congrArg Iso.hom h
  · intro h
    exact Iso.ext h

/-- All whole original comparisons of the two independent objects,
with the original theory isomorphism at the specified index arrow. -/
abbrev IndependentWholeAtIndex :=
  IndependentOriginalWholeHom M N lm rho
    (independentIndexedTargetRelations (alignment := alignment) (i := i) N ln)
    (originalIndexVertexTheoryIso J φ)

/-- Select whole isomorphisms on the common shape whose vertex bases implement the fixed translation
arrow of Definition 8.5. -/
private abbrev independentCommonFiber :=
  {W : independentDiagramAtShape (alignment i) M lm ≅ independentDiagramAtShape (alignment j) N ln //
    ∀ v : S.Vertex, (W.hom.app ((Quotient.functor S.NamedRelation).obj v)).base ≫
      eqToHom (independentDiagramAtShape_vertexTheory (alignment j) N ln v) =
      eqToHom (independentDiagramAtShape_vertexTheory (alignment i) M lm v) ≫ J.map φ v}

/-- Reindexing the actual independent whole Hom retains exactly the same
prescribed index, quotient paths and complete original vertex components. -/
def independentWholeAtIndexEquiv :
    IndependentWholeAtIndex J φ M N lm ln ≃ independentCommonFiber J φ M N lm ln :=
  Equiv.subtypeEquiv (commonIso (alignment := alignment) M N lm ln) (fun W =>
    ⟨fun h v => by
      obtain ⟨z, rfl⟩ := vertexOfEq_surjective (alignment i) v
      exact (label_iff J φ M N lm ln W z).1 (h z),
      fun h z => (label_iff J φ M N lm ln W z).2 (h (vertexOfEq (alignment i) z))⟩)

/-- Reindexing preserves the complete original native vertex isomorphism. -/
theorem independentWholeAtIndexEquiv_app
    (W : IndependentWholeAtIndex J φ M N lm ln) (z : (D i).shape.Vertex) :
    HEq (((independentWholeAtIndexEquiv J φ M N lm ln) W).val.app
      ((Quotient.functor S.NamedRelation).obj (vertexOfEq (alignment i) z)))
      (W.val.app ((Quotient.functor (D i).shape.NamedRelation).obj z)) :=
  descendedIsoAtCommonShapeEquiv_app (alignment i) (alignment j) (M.originalExecution lm) N.originalEdges ln
    (independentIndexedTargetRelations (alignment := alignment) (i := i) N ln) W.val z

end SHIGURE.ConstrainedChanges.PolynomialCandidateIndexedExecution
