import Formal.SHIGURE.Part3.ConstrainedChanges.PrimitiveDiagramData
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveHorizontalCoherence
import Formal.SHIGURE.Part3.SemanticChanges.PrimitiveChangeQuotientReadout

/-! # Actual set primitive data for arbitrary diagrams

Theorem 8.12's set instance keeps independent theories and models and an
original interpretation with primitive H on every edge. Its equations use
primitive representative transport. They are not semantic functor fields.

Implementation notes: representatives are local data; the public readback
lands in the existing primitive quotient, so no derivation tree or chosen
representative is asserted to be an invariant. Existing all-Hom recovery
is reused, and the actual arbitrary-theory assembly consumes the same η/κ
as every other realization mode.
-/

universe j hj u
noncomputable section
namespace SHIGURE.ConstrainedChanges
open CategoryTheory SemanticChanges

variable {J : Type j} [Category.{hj} J]

/-- Independent original set models and primitive H, before any diagram exists. -/
structure PrimitiveSetDiagramData where
  /-- The independent original theory at a shared vertex. -/
  theory : J → Theory.{u}
  /-- The original Structure together with all its Laws at that theory. -/
  model : ∀ i, Model (theory i)
  /-- Every original interpretation and primitive carrier map, including noninvertible ones. -/
  edge : ∀ {i l : J}, (i ⟶ l) → PrimitiveChangeRepresentative (model i) (model l)

namespace PrimitiveSetDiagramData
variable (D : PrimitiveSetDiagramData (J := J))

/-- Original identity and composite relations use mutual derivability and carrier transport. -/
structure Laws : Prop where
  /-- The supplied identity H is primitively related to the original identity family. -/
  identity (i : J) : PrimitiveChangeRepresentative.Related (D.edge (𝟙 i))
    ⟨Interpretation.identity (D.theory i), primitiveIdentity (D.model i)⟩
  /-- The independently supplied composite H agrees with the correctly translated middle component. -/
  composition {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    PrimitiveChangeRepresentative.Related (D.edge (f ≫ g))
      ⟨(D.edge g).1.comp (D.edge f).1, primitiveHorizontal (D.edge f).2 (D.edge g).2⟩

/-- The original raw identity evaluates to the actual total-category identity, including η. -/
theorem primitive_identity_total {T : Theory.{u}} (A : Model T) :
    (primitiveIdentity A).toTotalHom = 𝟙 (TotalModel.ofModel T A) := by
  apply Pseudofunctor.CoGrothendieck.Hom.ext
    ((primitiveIdentity A).toTotalHom) (𝟙 (TotalModel.ofModel T A)) (Theory.ofInterpretation_id T)
  simp only [eqToHom_refl, CategoryTheory.Category.comp_id]
  change (primitiveIdentity A).toModelHom = TotalModel.state (𝟙 (TotalModel.ofModel T A))
  rw [primitiveIdentity_toModelHom, TotalModel.state_id]
  rfl

/-- Primitive identity transport yields equality of the entire original total arrows. -/
theorem edge_identity (law : D.Laws) (i : J) :
    (D.edge (𝟙 i)).toTotalHom = 𝟙 (TotalModel.ofModel (D.theory i) (D.model i)) :=
  (PrimitiveChangeRepresentative.toTotalHom_eq_of_related (law.identity i)).trans
    (primitive_identity_total (D.model i))

/-- Primitive composition generates the actual total composite with its original κ. -/
theorem edge_composition (law : D.Laws) {i l m : J} (f : i ⟶ l) (g : l ⟶ m) :
    (D.edge (f ≫ g)).toTotalHom = (D.edge f).toTotalHom ≫ (D.edge g).toTotalHom :=
  (PrimitiveChangeRepresentative.toTotalHom_eq_of_related (law.composition f g)).trans
    (primitiveHorizontal_toTotalHom (D.edge f).2 (D.edge g).2)

/-- Supply the actual arbitrary-theory assembly with independently generated primitive edge components. -/
def totalData : PrimitiveTotalDiagramData (J := J) setTheorySemantics where
  theory := D.theory
  model := D.model
  translation f := Theory.ofInterpretation (D.edge f).1
  state f := (D.edge f).2.toModelHom

/-- Primitive identity and composition imply all original quotient-theory equations. -/
theorem baseLaws (law : D.Laws) : D.totalData.BaseLaws := by
  constructor
  · intro i
    exact congrArg TotalModel.theory (D.edge_identity law i)
  · intro i l m f g
    exact congrArg TotalModel.theory (D.edge_composition law f g)

/-- The original primitive equations imply the complete transported η/κ state equations. -/
theorem stateLaws (law : D.Laws) : D.totalData.StateLaws (D.baseLaws law) := by
  constructor
  · intro i
    obtain ⟨_, hs⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (D.edge_identity law i)
    exact hs
  · intro i l m f g
    obtain ⟨_, hs⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).1 (D.edge_composition law f g)
    exact hs

/-- The actual functor is generated from original primitive data, rather than supplied as a field. -/
def toFunctor (law : D.Laws) : J ⥤ TotalModel.{u} :=
  D.totalData.toFunctor (D.baseLaws law) (D.stateLaws law)

/-- The generated diagram retains every whole original total edge. -/
theorem toFunctor_map (law : D.Laws) {i l : J} (f : i ⟶ l) :
    (D.toFunctor law).map f = (D.edge f).toTotalHom := rfl

/-- Whole-arrow inverse recovery keeps the original primitive quotient class at every edge. -/
theorem toFunctor_map_readback (law : D.Laws) {i l : J} (f : i ⟶ l) :
    PrimitiveChangeQuotient.ofTotalHom ((D.toFunctor law).map f) =
      PrimitiveChangeQuotient.mk (D.edge f).1 (D.edge f).2 :=
  PrimitiveChangeQuotient.ofTotalHom_primitive (D.edge f).2

/-- The generated diagram retains every original primitive carrier value on every edge. -/
theorem toFunctor_map_apply (law : D.Laws) {i l : J} (f : i ⟶ l)
    (s : (D.theory i).signature.SortType) (x : (D.model i).obj.carrier s) :
    (TotalModel.state ((D.toFunctor law).map f)).hom.onSort s x = (D.edge f).2.onSort s x := rfl

end PrimitiveSetDiagramData
end SHIGURE.ConstrainedChanges
