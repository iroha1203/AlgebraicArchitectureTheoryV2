import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Formal.SHIGURE.Part7.LocalReconstruction.GraphExamples
import Mathlib.CategoryTheory.Core

/-! # Independent object and comparison fields before admission (Setting 22.4)

## Implementation notes

Use the same finite graph and dependent row operations as in Example 22.2b.
The fields of an endpoint, a state, and a choice over that state have
different types. Products and dependent sums specify those questions in
order, before testing the Laws. A comparison of endpoints uses two sets of
rows and two equations. Merely recording isomorphism of the endpoints
would not retain a particular comparison or any of its witness transport.
-/

noncomputable section

universe u v w

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory Geometry

/-- The primitive row formats for a component and for its directed maps.
The format of the maps can depend on *both* recovered endpoints. -/
structure Fields (C : Type u) [Category.{v} C] where
  /-- Component queries, before any further test on the whole record. -/
  objects : Rows.{u,u} C
  /-- Primitive answers and equations for a map of the specified components. -/
  arrows : ∀ x y : C, Rows.{v,w} (x ⟶ y)

namespace Fields

variable {C : Type u} [Category.{v} C] (p : Fields.{u,v,w} C)

/-- The two comparison directions have their own queries. Only the two identity
tests restrict the recovered maps, independently of any record predicate. -/
def isomorphisms (x y : C) : Rows.{v,w} (x ≅ y) :=
  (((p.arrows x y).pair (p.arrows y x)).check
    (fun a => a.1 ≫ a.2 = 𝟙 x ∧ a.2 ≫ a.1 = 𝟙 y)).pack
    { toFun := fun a => ⟨a.val.1, a.val.2, a.property.1, a.property.2⟩
      invFun := fun e => ⟨(e.hom, e.inv), e.hom_inv_id, e.inv_hom_id⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- On the core keep the object queries and the forward and inverse comparisons. -/
def core : Fields.{u,v,w} (Core C) where
  objects := p.objects.pack ⟨Core.mk, Core.of, fun _ => rfl, fun _ => rfl⟩
  arrows x y := (p.isomorphisms x.of y.of).pack
    ⟨CoreHom.mk, CoreHom.iso, fun _ => rfl, fun _ => rfl⟩

/-- The two projections recover the actual endpoint maps, including the inverse. -/
theorem directions (x y : Core C) (t : (p.core.arrows x y).Data) :
    ((p.core.arrows x y).assemble t).iso.hom = (p.arrows x.of y.of).assemble t.val.1 ∧
    ((p.core.arrows x y).assemble t).iso.inv = (p.arrows y.of x.of).assemble t.val.2 :=
  ⟨rfl, rfl⟩

open GraphExamples

/-- The identity on the smaller structure has inverse data. Its directed map
into the larger structure collapses the carrier and cannot have such data. -/
theorem comparison_test :
    (∃ e : data false ≅ data false, e.hom = 𝟙 _) ∧
      ¬ ∃ e : data false ≅ data true, e.hom = collapse := by
  refine ⟨⟨Iso.refl _, rfl⟩, ?_⟩
  rintro ⟨e, h⟩
  have k (b : Bool) := congrArg (fun f : data false ⟶ data false => f.onSort () b) e.hom_inv_id
  rw [h] at k
  exact Bool.false_ne_true ((k false).symm.trans (k true))

end Fields

end SHIGURE.Reconstruction.Relative
