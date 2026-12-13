import Formal.SHIGURE.Part3.ConstrainedChanges.ArithmeticDiagramObjects
import Formal.SHIGURE.Part3.ConstrainedChanges.FinitePolynomialDiagramNormalForms
import Formal.SHIGURE.Part3.SemanticChanges.PolynomialRealizations.ArithmeticModelIso

/-! # Simultaneous comparisons with polynomial Laws

The whole model groupoid is specified before adjoining the extra equations.
Every native comparison preserves them. The same comparison, with all
parameter and fixed conditions, is the image of a unique comparison of
the diagrams on the finite locus.
-/

universe u
noncomputable section
namespace SHIGURE.ConstrainedChanges.DiagramLaws

open CategoryTheory PolynomialRealizations SemanticChanges.CompletionCandidates

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
  {P : PolynomialDiagramSpec k} (L : DiagramLaws P)

/-- Impose no additional condition on any native comparison. -/
def models : ObjectProperty (SemanticDiagram P R) := L.Holds

/-- All vertex conditions are invariant under the original simultaneous isomorphisms. -/
theorem comparison_iff {D E : SemanticDiagram P R} (a : WholeDiagramComparison D E) :
    L.Holds D ↔ L.Holds E :=
  forall_congr' fun v => forall_congr' fun i =>
    (a.vertexIso v).satisfiesLaw_iff (algebraMap k R) (L.law v i).2.2

/-- Forget just the proof of the extra equations in the semantic object. -/
def comparison {D E : SemanticDiagram L.compile R} (a : WholeDiagramComparison D E) :
    WholeDiagramComparison (L.forget D) (L.forget E) :=
  ⟨a.vertexIso, a.shared_source, a.shared_target, a.fixed, a.square, a.parameter⟩

/-- The original matrices at all vertices are recovered simultaneously. -/
theorem comparison_matrices {D E : SemanticDiagram L.compile R} (a : WholeDiagramComparison D E) :
    (L.comparison a).matrices = a.matrices := rfl

/-- Read the native models and all their actual comparison arrows. -/
def read : SemanticDiagram L.compile R ⥤ (L.models (R := R)).FullSubcategory where
  obj D := ⟨L.forget D, L.forget_holds D⟩
  map a := ObjectProperty.homMk (L.comparison a)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every simultaneous native arrow already contains the six required fields. -/
def readFullyFaithful : (L.read (R := R)).FullyFaithful where
  preimage a := ⟨a.hom.vertexIso, a.hom.shared_source, a.hom.shared_target,
    a.hom.fixed, a.hom.square, a.hom.parameter⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The inverse construction adds just the proved extra equations. -/
instance readIsEquivalence : (L.read (R := R)).IsEquivalence where
  faithful := L.readFullyFaithful.faithful
  full := L.readFullyFaithful.full
  essSurj := ⟨fun D => ⟨L.pack D.obj D.property, ⟨Iso.refl _⟩⟩⟩

/-- The actual Hpoly syntax of Theorem 8.6 evaluates to all independent
models satisfying the original vertex Laws and all their native arrows. -/
def evaluation :
    SyntaxGroupoid (wholeDiagramPresentation L.compile (R := R)) ≌
      (L.models (R := R)).FullSubcategory :=
  (wholeDiagramEvaluationEquivalence L.compile).trans L.read.asEquivalence

end SHIGURE.ConstrainedChanges.DiagramLaws
