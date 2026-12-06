import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramData

/-! # All original fixed-theory completions and their independent comparisons

Theorem 8.12 at a fixed original theory: vertices, primitive edges and fixed
vertex isomorphisms are specified independently. Their identity, composition
and fixed-edge equations generate the actual completion. Every comparison
is separately described by its original vertex isomorphisms and equations.

Implementation notes: mathlib's induced category inherits composition from
the actual completion groupoid. The independent raw comparison equivalence
below is essential: an induced Hom accessor alone would not expose the
original vertex maps or the fixed-identification equation.
-/

universe j hj k hk u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  (T : Theory.{u}) (ι : K ⥤ J) (fixed : K ⥤ Model T)

/-- The independent original diagram and the original fixed isomorphisms, before imposing any Laws. -/
structure PrimitiveFixedCompletionData where
  /-- Shared original vertices and primitive H at every edge. -/
  diagram : PrimitiveFixedDiagramData (J := J) T
  /-- Every prescribed fixed vertex is identified by its original whole model isomorphism. -/
  fixedIso : ∀ q, diagram.vertex (ι.obj q) ≅ fixed.obj q

namespace PrimitiveFixedCompletionData
variable {T ι fixed} (D : PrimitiveFixedCompletionData T ι fixed)

/-- The original diagram equations and the naturality of every fixed edge. -/
structure Laws : Prop where
  /-- All raw identity and composition equations on the original carrier maps. -/
  diagram : D.diagram.Laws
  /-- The fixed comparison retains the whole original edge, including all primitive values. -/
  naturality {q r : K} (f : q ⟶ r) :
    ObjectProperty.homMk (D.diagram.edge (ι.map f)) ≫ (D.fixedIso r).hom =
      (D.fixedIso q).hom ≫ fixed.map f

/-- Generate the independent semantic completion from the original component data and equations. -/
def evaluate (law : D.Laws) : DiagramCompletion ι fixed :=
  D.diagram.toCompletion law.diagram ι fixed D.fixedIso law.naturality

end PrimitiveFixedCompletionData

/-- All independently specified original completion data satisfying their original equations. -/
abbrev LawfulPrimitiveFixedCompletion :=
  {D : PrimitiveFixedCompletionData T ι fixed // D.Laws}

/-- The original completion object evaluated in the actual semantic groupoid. -/
def lawfulPrimitiveFixedCompletionEval (D : LawfulPrimitiveFixedCompletion T ι fixed) :
    DiagramCompletion ι fixed := D.val.evaluate D.property

/-- Original primitive completion objects, inheriting only composition and inversion from the actual groupoid. -/
abbrev PrimitiveFixedCompletion :=
  InducedCategory (DiagramCompletion ι fixed) (lawfulPrimitiveFixedCompletionEval T ι fixed)

namespace PrimitiveFixedCompletion
variable {T ι fixed}

/-- Independent original vertex isomorphisms, full edge squares and the full fixed-identification equation. -/
structure Comparison (D E : PrimitiveFixedCompletion T ι fixed) where
  /-- No original vertex comparison is discarded. -/
  vertexIso : ∀ i, D.val.diagram.vertex i ≅ E.val.diagram.vertex i
  /-- Every primitive edge commutes with its two original vertex comparisons. -/
  edge {i l : J} (f : i ⟶ l) :
    ObjectProperty.homMk (D.val.diagram.edge f) ≫ (vertexIso l).hom =
      (vertexIso i).hom ≫ ObjectProperty.homMk (E.val.diagram.edge f)
  /-- Equation (8.2) at each fixed vertex, retaining the original α on both sides. -/
  fixed (q : K) : (vertexIso (ι.obj q)).hom ≫ (E.val.fixedIso q).hom = (D.val.fixedIso q).hom

namespace Comparison
variable {D E : PrimitiveFixedCompletion T ι fixed}

/-- Original comparisons are determined by all their whole vertex isomorphisms. -/
@[ext] theorem ext {c d : Comparison D E} (h : ∀ i, c.vertexIso i = d.vertexIso i) : c = d := by
  have hv := funext h
  cases c
  cases d
  cases hv
  rfl

/-- The original edge equations generate the full natural isomorphism of actual diagrams. -/
def diagramIso (c : Comparison D E) :
    D.val.diagram.toFunctor D.property.diagram ≅ E.val.diagram.toFunctor E.property.diagram :=
  NatIso.ofComponents c.vertexIso (fun f => c.edge f)

/-- Construct the whole actual comparison, including its fixed-identification equation. -/
def toSemantic (c : Comparison D E) :
    lawfulPrimitiveFixedCompletionEval T ι fixed D ⟶ lawfulPrimitiveFixedCompletionEval T ι fixed E :=
  endpointFiberHom (diagramRestriction ι) (Core.mk fixed) (Core.isoMk c.diagramIso).hom (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext q
    exact c.fixed q)

/-- Read original vertex isomorphisms from an arbitrary actual completion comparison. -/
def ofSemantic
    (f : lawfulPrimitiveFixedCompletionEval T ι fixed D ⟶ lawfulPrimitiveFixedCompletionEval T ι fixed E) :
    Comparison D E where
  vertexIso i := f.fst.iso.app i
  edge g := f.fst.iso.hom.naturality g
  fixed q := by
    have h := endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) f
    exact congrArg (fun g :
      (diagramRestriction ι).obj (lawfulPrimitiveFixedCompletionEval T ι fixed D).fst ⟶ Core.mk fixed =>
        g.iso.hom.app q) h

/-- Reading a constructed comparison restores every original vertex isomorphism and both kinds of equation. -/
@[simp] theorem ofSemantic_toSemantic (c : Comparison D E) : ofSemantic c.toSemantic = c :=
  ext (fun _ => rfl)

/-- Reconstructing an arbitrary semantic comparison restores its entire original map. -/
@[simp] theorem toSemantic_ofSemantic
    (f : lawfulPrimitiveFixedCompletionEval T ι fixed D ⟶ lawfulPrimitiveFixedCompletionEval T ι fixed E) :
    (ofSemantic f).toSemantic = f := by
  apply CategoricalPullback.hom_ext
  · apply Core.hom_ext
    ext i
    rfl
  · exact Subsingleton.elim _ _

/-- Original component comparisons construct actual maps in the primitive groupoid. -/
def toHom (c : Comparison D E) : D ⟶ E := InducedCategory.homMk c.toSemantic

/-- Every primitive-groupoid map is read in the original independent component presentation. -/
def ofHom (f : D ⟶ E) : Comparison D E := ofSemantic f.hom

/-- All original fixed-diagram comparisons are exactly all maps of the primitive groupoid. -/
def homEquiv (D E : PrimitiveFixedCompletion T ι fixed) : Comparison D E ≃ (D ⟶ E) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofSemantic_toSemantic
  right_inv f := InducedCategory.hom_ext (toSemantic_ofSemantic f.hom)

/-- The semantic comparison retains the complete original vertex isomorphism at every vertex. -/
theorem toSemantic_vertex (c : Comparison D E) (i : J) :
    c.toSemantic.fst.iso.app i = c.vertexIso i := rfl

end Comparison
end PrimitiveFixedCompletion

/-- Evaluation on all original completion objects and all comparison maps. -/
def primitiveFixedCompletionEvaluation :
    PrimitiveFixedCompletion T ι fixed ⥤ DiagramCompletion ι fixed :=
  inducedFunctor (lawfulPrimitiveFixedCompletionEval T ι fixed)

/-- Whole original comparison maps are detected and recovered by actual evaluation. -/
def primitiveFixedCompletionEvaluationFullyFaithful :
    (primitiveFixedCompletionEvaluation T ι fixed).FullyFaithful :=
  fullyFaithfulInducedFunctor (lawfulPrimitiveFixedCompletionEval T ι fixed)

/-- Read every actual fixed-theory functor into its original Structures and primitive structure maps. -/
def readPrimitiveFixedDiagram (D : J ⥤ Model T) : PrimitiveFixedDiagramData (J := J) T where
  vertex := D.obj
  edge f := (D.map f).hom

/-- Actual functor identities and composites imply precisely the original carrier equations. -/
theorem readPrimitiveFixedDiagram_laws (D : J ⥤ Model T) : (readPrimitiveFixedDiagram T D).Laws := by
  constructor
  · intro i s x
    exact congrArg (fun f : D.obj i ⟶ D.obj i => f.hom.onSort s x) (D.map_id i)
  · intro i l m f g s x
    exact congrArg (fun h : D.obj i ⟶ D.obj m => h.hom.onSort s x) (D.map_comp f g)

/-- Reading any actual completion retains its original diagram and every original fixed-isomorphism component. -/
def readPrimitiveFixedCompletion (X : DiagramCompletion ι fixed) : LawfulPrimitiveFixedCompletion T ι fixed :=
  ⟨⟨readPrimitiveFixedDiagram T X.fst.of, fun q => (fixedIdentification ι fixed X).app q⟩,
    ⟨readPrimitiveFixedDiagram_laws T X.fst.of, fun f => (fixedIdentification ι fixed X).hom.naturality f⟩⟩

/-- Every arbitrary actual diagram is recovered whole by reading and evaluating its original data. -/
theorem evaluate_readPrimitiveFixedDiagram (D : J ⥤ Model T) :
    (readPrimitiveFixedDiagram T D).toFunctor (readPrimitiveFixedDiagram_laws T D) = D := rfl

/-- Every actual completion is recovered whole, including the complete fixed natural identification. -/
theorem evaluate_readPrimitiveFixedCompletion (X : DiagramCompletion ι fixed) :
    lawfulPrimitiveFixedCompletionEval T ι fixed (readPrimitiveFixedCompletion T ι fixed X) = X := by
  rcases X with ⟨⟨D⟩, ⟨⟨⟩⟩, α⟩
  apply congrArg (fun β : (diagramRestriction ι).obj (Core.mk D) ≅ Core.mk fixed =>
    (⟨Core.mk D, Discrete.mk PUnit.unit, β⟩ : DiagramCompletion ι fixed))
  apply Iso.ext
  apply Core.hom_ext
  apply NatTrans.ext
  funext q
  rfl

end SHIGURE.ConstrainedChanges
