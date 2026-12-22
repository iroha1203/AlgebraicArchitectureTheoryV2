import Formal.SHIGURE.Part7.LocalReconstruction.GeometryReconstruction

/-! # Forward and inverse comparison entries of the reconstructed records (Example 22.2b)

## Implementation notes

The slots below are projections from the actual local Hom. They make
explicit the different roles of a directed coefficient graph, an Atom
bijection, and the additional raw and realization inverse graphs in the
explicit convention.
-/

noncomputable section

universe u v

namespace SHIGURE.Reconstruction.Geometry.LocalRecord

open CategoryTheory

variable {m : Mode} {glue : Bool} {L : Type u} {X Y Z : LocalRecord.{u,v} m glue L}

/-- Raw slots always use the ring operations reconstructed at their own endpoint. -/
local instance coefficientRing (A : Record.{u,v} m glue L) :
    CommRing A.names.Coeff := A.data.ring

/-- The directed coefficient graph, before any raw or quotient comparison is formed. -/
def coefficientGraph (f : X ⟶ Y) :
    FunctionGraph X.realize.names.Coeff Y.realize.names.Coeff :=
  f.val.2.2.1.1.val

/-- It is exactly the usual, potentially noninjective, coefficient homomorphism. -/
theorem coefficient_slot (f : X ⟶ Y) (x : X.realize.names.Coeff) (y : Y.realize.names.Coeff) :
    (coefficientGraph f).graph () x y ↔
      ((assembly m glue L).map f).val.raw.coefficient x = y :=
  FunctionGraph.mem_iff _ _ _

/-- The coefficient graph of the identity is precisely the diagonal. -/
theorem coefficient_id (X : LocalRecord.{u,v} m glue L) (x y : X.realize.names.Coeff) :
    (coefficientGraph (𝟙 X)).graph () x y ↔ x = y :=
  (coefficient_slot (𝟙 X) x y).trans (iff_of_eq (congrArg
    (fun f : X.realize ⟶ X.realize => f.val.raw.coefficient x = y)
    ((assembly m glue L).map_id X)))

/-- Composition on coefficient slots is the existential formula (22.1). -/
theorem coefficient_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.realize.names.Coeff)
    (z : Z.realize.names.Coeff) :
    (coefficientGraph (f ≫ g)).graph () x z ↔
      ∃ y, (coefficientGraph f).graph () x y ∧ (coefficientGraph g).graph () y z := by
  simp only [coefficient_slot]
  have e := congrArg (fun h : X.realize ⟶ Z.realize => h.val.raw.coefficient x)
    ((assembly m glue L).map_comp f g)
  constructor
  · intro h
    exact ⟨_, rfl, e.symm.trans h⟩
  · rintro ⟨_, rfl, h⟩
    exact e.trans h

/-- The two Atom graphs occur even in the fixed raw convention. -/
def atomGraphs (f : X ⟶ Y) :
    (Rows.bijection X.realize.names.Atom Y.realize.names.Atom).Data :=
  f.val.1.1.2.1

/-- Both directions of the Atom comparison have precisely their original values. -/
theorem atom_slots (f : X ⟶ Y) (x : X.realize.names.Atom) (y : Y.realize.names.Atom) :
    ((atomGraphs f).val.1.graph () x y ↔ ((assembly m glue L).map f).val.base.atom x = y) ∧
    ((atomGraphs f).val.2.graph () y x ↔ ((assembly m glue L).map f).val.base.atom.symm y = x) :=
  ⟨Rows.bijection_forward (atomGraphs f) x y, Rows.bijection_backward (atomGraphs f) x y⟩

section Explicit

variable {A B : LocalRecord.{u,v} .explicit glue L}

/-- The actual chart at the context reached by the comparison. -/
abbrev targetChart (f : A ⟶ B) (i : A.realize.names.Ctx) :=
  B.realize.names.chart (((assembly .explicit glue L).map f).val.context.arrows.obj i)

/-- These rows retain the dependent local-data and relation comparisons. -/
def chartGraphs (f : A ⟶ B) (i : A.realize.names.Ctx) :
    (Renaming.rows (A.realize.names.chart i) (targetChart f i)).Data :=
  f.val.2.2.1.2 i

/-- The coordinate inverse is the specified inverse in the complete record. -/
theorem coordinate_inverse (f : A ⟶ B) (i : A.realize.names.Ctx)
    (x : (A.realize.names.chart i).Coord) (y : (targetChart f i).Coord) :
    (chartGraphs f i).1.1.val.2.graph () y x ↔
      (((assembly .explicit glue L).map f).val.raw.atChart i).variableMap.symm y = x :=
  Rows.bijection_backward (chartGraphs f i).1.1 x y

/-- The local data have inverse slots in the fiber of that particular coordinate. -/
theorem datum_inverse (f : A ⟶ B) (i : A.realize.names.Ctx)
    (x : (A.realize.names.chart i).Coord) (a : (A.realize.names.chart i).LocalData x)
    (b : (targetChart f i).LocalData
      ((((assembly .explicit glue L).map f).val.raw.atChart i).variableMap x)) :
    ((chartGraphs f i).1.2 x).val.2.graph () b a ↔
      ((((assembly .explicit glue L).map f).val.raw.atChart i).data x).symm b = a :=
  Rows.bijection_backward ((chartGraphs f i).1.2 x) a b

/-- Relation-index inverses distinguish different names of identical polynomials. -/
theorem relation_inverse (f : A ⟶ B) (i : A.realize.names.Ctx)
    (x : (A.realize.names.chart i).Relation) (y : (targetChart f i).Relation) :
    (chartGraphs f i).2.val.2.graph () y x ↔
      (((assembly .explicit glue L).map f).val.raw.atChart i).relation.symm y = x :=
  Rows.bijection_backward (chartGraphs f i).2 x y

/-- All three types of inverse graphs remain visible in the explicit realization comparison. -/
theorem realization_inverses (f : A ⟶ B) (i : A.realize.names.Ctx) :
    let a := ((assembly .explicit glue L).map f).val
    let j := a.context.arrows.obj i
    (∀ x : A.realize.names.real.Support i, ∀ y : B.realize.names.real.Support j,
      (f.val.2.2.2.1 i).val.2.graph () y x ↔ Equiv.symm (a.realization.support i) y = x) ∧
    (∀ x : A.realize.names.real.Axis i, ∀ y : B.realize.names.real.Axis j,
      (f.val.2.2.2.2.1 i).val.2.graph () y x ↔ Equiv.symm (a.realization.axis i) y = x) ∧
    (∀ x : A.realize.names.real.Observable i, ∀ y : B.realize.names.real.Observable j,
      (f.val.2.2.2.2.2 i).val.2.graph () y x ↔ Equiv.symm (a.realization.observable i) y = x) :=
  ⟨Rows.bijection_backward (f.val.2.2.2.1 i),
    Rows.bijection_backward (f.val.2.2.2.2.1 i),
    Rows.bijection_backward (f.val.2.2.2.2.2 i)⟩

end Explicit

end SHIGURE.Reconstruction.Geometry.LocalRecord
