import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramQuotientEdges

/-! # Arbitrary diagrams of original primitive quotient changes

Theorem 8.12's changing-theory set objects retain an independent theory and
model at each shared vertex and the original primitive quotient at every
edge. The raw equations use only primitive identity and composition classes.

Implementation notes: the existing actual total category supplies η/κ after
the raw equations are evaluated. Inverse recovery reads every actual edge
with the established whole-Hom inverse; it never chooses representatives or
stores an already completed functor in the original data.
-/

universe j hj u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges

variable {J : Type j} [Category.{hj} J]

/-- The original independent theories, models and complete primitive quotient classes at every edge. -/
structure PrimitiveQuotientDiagramData where
  /-- Each original vertex theory is retained, rather than fixed globally. -/
  theory : J → Theory.{u}
  /-- The whole independently specified Structure and its original Laws. -/
  model : ∀ i, Model (theory i)
  /-- The complete primitive class identifies only actual representative transport. -/
  edge : ∀ {i l : J}, (i ⟶ l) → PrimitiveChangeQuotient (model i) (model l)

namespace PrimitiveQuotientDiagramData
variable (D : PrimitiveQuotientDiagramData (J := J))

/-- Original diagram equations are stated in the primitive quotient before semantic evaluation. -/
structure Laws : Prop where
  /-- The original identity quotient is the primitive identity H class. -/
  identity (i : J) : D.edge (𝟙 i) = primitiveDiagramIdentityClass (D.model i)
  /-- The original composite quotient is the primitive horizontal H class. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    D.edge (f ≫ g) = primitiveDiagramCompositeClass (D.edge f) (D.edge g)

/-- The actual total edge generated from its original whole primitive quotient. -/
def actualEdge {i l : J} (f : i ⟶ l) :
    TotalModel.ofModel (D.theory i) (D.model i) ⟶ TotalModel.ofModel (D.theory l) (D.model l) :=
  (D.edge f).toTotalHom

/-- Evaluate primitive identity equations as whole actual total identity arrows. -/
theorem actualEdge_identity (law : D.Laws) (i : J) :
    D.actualEdge (𝟙 i) = 𝟙 (TotalModel.ofModel (D.theory i) (D.model i)) :=
  (congrArg PrimitiveChangeQuotient.toTotalHom (law.identity i)).trans
    (primitiveDiagramIdentityClass_toTotalHom (D.model i))

/-- Evaluate primitive composite equations with their actual original κ. -/
theorem actualEdge_composition (law : D.Laws) {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    D.actualEdge (f ≫ g) = D.actualEdge f ≫ D.actualEdge g :=
  (congrArg PrimitiveChangeQuotient.toTotalHom (law.composition f g)).trans
    (primitiveDiagramCompositeClass_toTotalHom (D.edge f) (D.edge g))

/-- Original quotient components supply the existing arbitrary-total diagram assembly. -/
def totalData : PrimitiveTotalDiagramData (J := J) setTheorySemantics where
  theory := D.theory
  model := D.model
  translation f := (D.actualEdge f).base
  state f := (D.actualEdge f).fiber

/-- Raw quotient equations generate all base identity and composition Laws. -/
theorem baseLaws (law : D.Laws) : D.totalData.BaseLaws := by
  constructor
  · intro i
    exact congrArg TotalModel.theory (D.actualEdge_identity law i)
  · intro i l m f g
    exact congrArg TotalModel.theory (D.actualEdge_composition law f g)

/-- Raw quotient equations generate the whole original η/κ state equations and their base transports. -/
theorem stateLaws (law : D.Laws) : D.totalData.StateLaws (D.baseLaws law) := by
  constructor
  · intro i
    obtain ⟨_, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (D.actualEdge_identity law i)
    exact h
  · intro i l m f g
    obtain ⟨_, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (D.actualEdge_composition law f g)
    exact h

/-- Generate the actual total functor from the original primitive quotient equations. -/
def toFunctor (law : D.Laws) : J ⥤ TotalModel.{u} :=
  D.totalData.toFunctor (D.baseLaws law) (D.stateLaws law)

/-- Every original complete primitive class survives the semantic edge evaluation and inverse recovery. -/
theorem toFunctor_map_readback (law : D.Laws) {i l : J} (f : i ⟶ l) :
    PrimitiveChangeQuotient.ofTotalHom ((D.toFunctor law).map f) = D.edge f :=
  PrimitiveChangeQuotient.ofTotalHom_toTotalHom (D.edge f)

end PrimitiveQuotientDiagramData

/-- Read every original theory, original model and primitive quotient from an arbitrary actual total diagram. -/
def readPrimitiveQuotientDiagram (D : J ⥤ TotalModel.{u}) : PrimitiveQuotientDiagramData (J := J) where
  theory i := (D.obj i).base
  model i := (D.obj i).fiber
  edge f := PrimitiveChangeQuotient.ofTotalHom (D.map f)

/-- All arbitrary actual diagram identities and composites satisfy the original primitive quotient equations. -/
theorem readPrimitiveQuotientDiagram_laws (D : J ⥤ TotalModel.{u}) :
    (readPrimitiveQuotientDiagram D).Laws := by
  constructor
  · intro i
    exact (congrArg PrimitiveChangeQuotient.ofTotalHom (D.map_id i)).trans
      (primitiveDiagramIdentityClass_readback (D.obj i).fiber)
  · intro i l m f g
    exact (congrArg PrimitiveChangeQuotient.ofTotalHom (D.map_comp f g)).trans
      (primitiveDiagramCompositeClass_readback (D.map f) (D.map g)).symm

/-- Reading and evaluating restores every whole actual diagram edge. -/
theorem evaluate_readPrimitiveQuotientDiagram_map (D : J ⥤ TotalModel.{u}) {i l : J} (f : i ⟶ l) :
    ((readPrimitiveQuotientDiagram D).toFunctor (readPrimitiveQuotientDiagram_laws D)).map f = D.map f :=
  PrimitiveChangeQuotient.toTotalHom_ofTotalHom (D.map f)

/-- The whole actual diagram, including all vertices and every edge, is recovered. -/
theorem evaluate_readPrimitiveQuotientDiagram (D : J ⥤ TotalModel.{u}) :
    (readPrimitiveQuotientDiagram D).toFunctor (readPrimitiveQuotientDiagram_laws D) = D := by
  apply CategoryTheory.Functor.hext
    (F := (readPrimitiveQuotientDiagram D).toFunctor (readPrimitiveQuotientDiagram_laws D))
    (G := D) (fun (_ : J) => rfl)
  intro i l f
  exact heq_of_eq (evaluate_readPrimitiveQuotientDiagram_map D f)

end SHIGURE.ConstrainedChanges
