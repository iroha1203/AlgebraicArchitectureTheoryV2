import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramRecoveryEquivalence

/-! # All total diagrams with their original theory and state comparisons

Theorem 8.12's total-category part retains θ at all vertices, the original
state H on every edge, fixed γ and state isomorphisms, and all η/κ equations.
Every actual completion is read back componentwise, and the existing full
endpoint classification recovers all λ and state comparisons.

Implementation notes: the original data constructs the actual functor;
no completed functor or equivalence is an input field. Composition and
inversion use mathlib's actual completion category. Independent original
comparison data is classified separately by the entire Hom equivalence.
-/

universe j hj k hk b hb w hw
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory CategoryTheory.Limits SemanticChanges Opposite

variable {J : Type j} [Category.{hj} J] {K : Type k} [Category.{hk} K]
  {B : Type b} [Category.{hb} B] (F : TheorySemantics.{b,hb,w,hw} B)
  (ι : K ⥤ J) (fixed : K ⥤ TotalCategory F)

/-- Reconstruction lemma for Theorem 8.12. The endpoint isomorphism round trip recovers its full
forward arrow for use in the fixed diagram comparison. -/
theorem totalEndpointIso_ofIso_toHom {X Y : TotalCategory F} (e : X ≅ Y) :
    (TotalEndpointIso.ofIso e).toHom = e.hom :=
  congrArg Iso.hom (TotalEndpointIso.toIso_ofIso e)

/-- Original total diagram data and each independent fixed theory/state identification. -/
structure PrimitiveTotalCompletionData where
  /-- The independent original theories, models and base/state H at every edge. -/
  diagram : PrimitiveTotalDiagramData (J := J) F
  /-- Every fixed γ and original state isomorphism is retained before naturality is tested. -/
  fixedIso : ∀ q, TotalEndpointIso F (diagram.vertex (ι.obj q)) (fixed.obj q)

namespace PrimitiveTotalCompletionData
variable {F ι fixed} (D : PrimitiveTotalCompletionData F ι fixed)

/-- Original base and η/κ state equations, together with every fixed-edge theory/state square. -/
structure Laws : Prop where
  /-- The whole quotient-theory identity and composite equations. -/
  base : D.diagram.BaseLaws
  /-- Both original state-composition comparisons and their dependent theory transport. -/
  state : D.diagram.StateLaws base
  /-- Naturality of the fixed γ and state comparison, retaining both original κ terms. -/
  fixed {q r : K} (f : q ⟶ r) :
    (TotalComparisonData.mk (D.fixedIso q) (D.fixedIso r)).Square (D.diagram.edge (ι.map f)) (fixed.map f)

/-- Construct the actual completion from all original theory/state components and their equations. -/
def evaluate (law : D.Laws) : DiagramCompletion ι fixed :=
  D.diagram.toCompletion law.base law.state ι fixed D.fixedIso law.fixed

end PrimitiveTotalCompletionData

/-- Every independent original total completion satisfying the displayed original equations. -/
abbrev LawfulPrimitiveTotalCompletion :=
  {D : PrimitiveTotalCompletionData F ι fixed // D.Laws}

/-- Whole actual evaluation on an original lawful total completion. -/
def lawfulPrimitiveTotalCompletionEval (D : LawfulPrimitiveTotalCompletion F ι fixed) :
    DiagramCompletion ι fixed := D.val.evaluate D.property

/-- Original total completion objects with the actual composition and inversion of all comparisons. -/
abbrev PrimitiveTotalCompletion :=
  InducedCategory (DiagramCompletion ι fixed) (lawfulPrimitiveTotalCompletionEval F ι fixed)

namespace PrimitiveTotalCompletion
variable {F ι fixed}

/-- Independent original λ/state comparisons and every original edge/fixed κ-square. -/
structure Comparison (D E : PrimitiveTotalCompletion F ι fixed) where
  /-- All original vertex theory isomorphisms and original-fiber state isomorphisms. -/
  vertexIso : ∀ i, TotalEndpointIso F (D.val.diagram.vertex i) (E.val.diagram.vertex i)
  /-- Every whole original edge is tested by the literal theory/state square. -/
  edge {i l : J} (f : i ⟶ l) :
    (TotalComparisonData.mk (vertexIso i) (vertexIso l)).Square (D.val.diagram.edge f) (E.val.diagram.edge f)
  /-- Equation (8.2), expressed by the same raw κ-square and the original fixed target identity. -/
  fixed (q : K) :
    (TotalComparisonData.mk (vertexIso (ι.obj q)) (TotalEndpointIso.ofIso (Iso.refl (fixed.obj q)))).Square
      (D.val.fixedIso q).toHom (E.val.fixedIso q).toHom

namespace Comparison
variable {D E : PrimitiveTotalCompletion F ι fixed}

/-- Original total comparisons are determined by all their whole original endpoint data. -/
@[ext] theorem ext {c d : Comparison D E} (h : ∀ i, c.vertexIso i = d.vertexIso i) : c = d := by
  have hv := funext h
  cases c
  cases d
  cases hv
  rfl

/-- The literal original edge squares generate the full total natural isomorphism. -/
def diagramIso (c : Comparison D E) :
    D.val.diagram.toFunctor D.property.base D.property.state ≅
      E.val.diagram.toFunctor E.property.base E.property.state :=
  D.val.diagram.comparison D.property.base D.property.state E.property.base E.property.state c.vertexIso c.edge

/-- Construct the actual completion comparison without discarding its fixed γ/state equation. -/
def toSemantic (c : Comparison D E) :
    lawfulPrimitiveTotalCompletionEval F ι fixed D ⟶ lawfulPrimitiveTotalCompletionEval F ι fixed E :=
  endpointFiberHom (diagramRestriction ι) (Core.mk fixed) (Core.isoMk c.diagramIso).hom (by
    apply Core.hom_ext
    apply NatTrans.ext
    funext q
    have h := (TotalComparisonData.square_iff _ _ _).1 (c.fixed q)
    simpa only [totalEndpointIso_ofIso_toHom, Iso.refl_hom, CategoryTheory.Category.comp_id] using h)

/-- Read all λ and original state isomorphisms from an arbitrary actual completion comparison. -/
def ofSemantic
    (f : lawfulPrimitiveTotalCompletionEval F ι fixed D ⟶ lawfulPrimitiveTotalCompletionEval F ι fixed E) :
    Comparison D E where
  vertexIso i := TotalEndpointIso.ofIso (f.fst.iso.app i)
  edge g := by
    apply (TotalComparisonData.square_iff _ _ _).2
    simpa only [totalEndpointIso_ofIso_toHom] using (f.fst.iso.hom.naturality g).symm
  fixed q := by
    apply (TotalComparisonData.square_iff _ _ _).2
    have h := endpointFiber_hom_condition (diagramRestriction ι) (Core.mk fixed) f
    have hq := congrArg (fun g :
      (diagramRestriction ι).obj (lawfulPrimitiveTotalCompletionEval F ι fixed D).fst ⟶ Core.mk fixed =>
        g.iso.hom.app q) h
    simpa only [totalEndpointIso_ofIso_toHom, Iso.refl_hom, CategoryTheory.Category.comp_id] using hq

/-- Reading a generated comparison restores the entire original λ and state input at every vertex. -/
@[simp] theorem ofSemantic_toSemantic (c : Comparison D E) : ofSemantic c.toSemantic = c := by
  apply ext
  intro i
  exact TotalEndpointIso.ofIso_toIso (c.vertexIso i)

/-- Reconstructing any actual comparison restores the whole actual Hom. -/
@[simp] theorem toSemantic_ofSemantic
    (f : lawfulPrimitiveTotalCompletionEval F ι fixed D ⟶ lawfulPrimitiveTotalCompletionEval F ι fixed E) :
    (ofSemantic f).toSemantic = f := by
  apply CategoricalPullback.hom_ext
  · apply Core.hom_ext
    apply NatTrans.ext
    funext i
    exact totalEndpointIso_ofIso_toHom F (f.fst.iso.app i)
  · exact Subsingleton.elim _ _

/-- The original component data construct the actual primitive-completion map. -/
def toHom (c : Comparison D E) : D ⟶ E := InducedCategory.homMk c.toSemantic

/-- Every primitive-completion map is read as its full original endpoint and equation data. -/
def ofHom (f : D ⟶ E) : Comparison D E := ofSemantic f.hom

/-- Every original comparison is recovered, and every actual Hom occurs in the original presentation. -/
def homEquiv (D E : PrimitiveTotalCompletion F ι fixed) : Comparison D E ≃ (D ⟶ E) where
  toFun := toHom
  invFun := ofHom
  left_inv := ofSemantic_toSemantic
  right_inv f := InducedCategory.hom_ext (toSemantic_ofSemantic f.hom)

/-- The original independent theory λ is read literally from the evaluated comparison. -/
theorem toSemantic_theory (c : Comparison D E) (i : J) :
    (c.toSemantic.fst.iso.hom.app i).base = (c.vertexIso i).theoryIso.hom := rfl

/-- The original whole state comparison is retained in the original theory fiber. -/
theorem toSemantic_state (c : Comparison D E) (i : J) :
    (c.toSemantic.fst.iso.hom.app i).fiber = (c.vertexIso i).stateIso.hom := rfl

end Comparison
end PrimitiveTotalCompletion

/-- Read the original theory, model, quotient translation and whole state at every vertex and edge. -/
def readPrimitiveTotalDiagram (D : J ⥤ TotalCategory F) : PrimitiveTotalDiagramData (J := J) F where
  theory i := (D.obj i).base
  model i := (D.obj i).fiber
  translation f := (D.map f).base
  state f := (D.map f).fiber

/-- Actual functor identities and composites supply the original quotient-base equations. -/
theorem readPrimitiveTotalDiagram_baseLaws (D : J ⥤ TotalCategory F) :
    (readPrimitiveTotalDiagram F D).BaseLaws := by
  constructor
  · intro i
    exact congrArg (fun f : D.obj i ⟶ D.obj i => f.base) (D.map_id i)
  · intro i l m f g
    exact congrArg (fun h : D.obj i ⟶ D.obj m => h.base) (D.map_comp f g)

/-- Actual total composition supplies every original η/κ state formula and dependent base transport. -/
theorem readPrimitiveTotalDiagram_stateLaws (D : J ⥤ TotalCategory F) :
    (readPrimitiveTotalDiagram F D).StateLaws (readPrimitiveTotalDiagram_baseLaws F D) := by
  constructor
  · intro i
    obtain ⟨_, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (D.map_id i)
    exact h
  · intro i l m f g
    obtain ⟨_, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (D.map_comp f g)
    exact h

/-- Every arbitrary actual completion is read into the independent original total data, with all fixed γ/state isomorphisms. -/
def readPrimitiveTotalCompletion (X : DiagramCompletion ι fixed) : LawfulPrimitiveTotalCompletion F ι fixed :=
  ⟨⟨readPrimitiveTotalDiagram F X.fst.of, fun q => TotalEndpointIso.ofIso ((fixedIdentification ι fixed X).app q)⟩,
    ⟨readPrimitiveTotalDiagram_baseLaws F X.fst.of, readPrimitiveTotalDiagram_stateLaws F X.fst.of, by
      intro q r f
      apply (TotalComparisonData.square_iff _ _ _).2
      simpa only [totalEndpointIso_ofIso_toHom] using ((fixedIdentification ι fixed X).hom.naturality f).symm⟩⟩

/-- The entire actual functor survives reading and evaluating the original total components. -/
theorem evaluate_readPrimitiveTotalDiagram (D : J ⥤ TotalCategory F) :
    (readPrimitiveTotalDiagram F D).toFunctor (readPrimitiveTotalDiagram_baseLaws F D)
      (readPrimitiveTotalDiagram_stateLaws F D) = D := rfl

/-- The whole actual completion is restored, including the complete original fixed γ/state natural isomorphism. -/
theorem evaluate_readPrimitiveTotalCompletion (X : DiagramCompletion ι fixed) :
    lawfulPrimitiveTotalCompletionEval F ι fixed (readPrimitiveTotalCompletion F ι fixed X) = X := by
  rcases X with ⟨⟨D⟩, ⟨⟨⟩⟩, α⟩
  apply congrArg (fun β : (diagramRestriction ι).obj (Core.mk D) ≅ Core.mk fixed =>
    (⟨Core.mk D, Discrete.mk PUnit.unit, β⟩ : DiagramCompletion ι fixed))
  apply Iso.ext
  apply Core.hom_ext
  apply NatTrans.ext
  funext q
  exact totalEndpointIso_ofIso_toHom F (α.hom.iso.app q)

/-- Theorem 8.12: every original total completion and all its λ/state comparisons present all actual completions. -/
def primitiveTotalDiagramEvaluationEquivalence :
    PrimitiveTotalCompletion F ι fixed ≌ DiagramCompletion ι fixed :=
  inducedDiagramRecoveryEquivalence (lawfulPrimitiveTotalCompletionEval F ι fixed)
    (readPrimitiveTotalCompletion F ι fixed)
    (fun X => eqToIso (evaluate_readPrimitiveTotalCompletion F ι fixed X))

/-- The explicit inverse reads the entire original object and fixed identification. -/
theorem primitiveTotalDiagramEvaluation_inverse_obj (X : DiagramCompletion ι fixed) :
    (primitiveTotalDiagramEvaluationEquivalence F ι fixed).inverse.obj X = readPrimitiveTotalCompletion F ι fixed X := rfl

/-- Whole original comparison recovery includes every independent λ, state isomorphism and fixed κ-square. -/
theorem primitiveTotalDiagramEvaluation_comparison_roundtrip
    {X Y : PrimitiveTotalCompletion F ι fixed} (c : PrimitiveTotalCompletion.Comparison X Y) :
    PrimitiveTotalCompletion.Comparison.ofHom
      (((primitiveTotalDiagramEvaluationEquivalence F ι fixed).unitIso.app X).hom ≫
        (primitiveTotalDiagramEvaluationEquivalence F ι fixed).inverse.map
          ((primitiveTotalDiagramEvaluationEquivalence F ι fixed).functor.map c.toHom) ≫
        ((primitiveTotalDiagramEvaluationEquivalence F ι fixed).unitIso.app Y).inv) = c := by
  rw [diagramEquivalence_hom_roundtrip]
  exact (PrimitiveTotalCompletion.Comparison.homEquiv X Y).symm_apply_apply c

end SHIGURE.ConstrainedChanges
