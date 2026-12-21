import Formal.SHIGURE.Part7.LocalReconstruction.RelativeFields
import Mathlib.CategoryTheory.Bicategory.Grothendieck

/-! # Witness comparisons over raw records (Definition 8.1 and Setting 22.4)

## Implementation notes

The witness at a raw arrow may depend on its endpoints, state and chosen
translation. A product with a fixed witness groupoid would lose this
dependence. After recovering the underlying square, ask for a comparison
with the transported witness in the fiber at its source.

When the witness category is given only by names and comparisons, use
the graphs of postcomposition on *all* incoming arrows. Commutation with
precomposition recovers a unique comparison by evaluation at the identity.
Concrete declarations may instead use their own more detailed field tables.
-/

noncomputable section

universe u v w j k l

namespace SHIGURE.Reconstruction.Relative.Fields

open CategoryTheory Geometry

variable {C : Type u} [Category.{v} C]

/-- Natural families of postcomposition graphs on the named comparisons. -/
def probes (x y : C) : Rows.{v,max u v} (x ⟶ y) :=
  ((Rows.graphs (fun z : C => z ⟶ x) (fun z : C => z ⟶ y)).check
    (fun a => ∀ (z z' : C) (h : z' ⟶ z) (f : z ⟶ x), a z' (h ≫ f) = h ≫ a z f)).pack
    { toFun := fun a => a.val x (𝟙 x)
      invFun := fun g => ⟨fun _ f => f ≫ g, fun _ _ h f => Category.assoc h f g⟩
      left_inv := by
        intro a
        apply Subtype.ext
        funext z h
        exact (a.property x z h (𝟙 x)).symm.trans (congrArg (a.val z) (Category.comp_id h))
      right_inv := Category.id_comp }

/-- Every original graph bit, at any probe, is recovered by that one comparison. -/
theorem probe_iff (x y : C) (t : (probes x y).Data) (z : C) (a : z ⟶ x) (b : z ⟶ y) :
    t.val.graph z a b ↔ a ≫ (probes x y).assemble t = b := by
  have h : t.val.apply z a = a ≫ (probes x y).assemble t := by
    have e := t.property x z a (𝟙 x)
    rw [Category.comp_id] at e
    exact e
  rw [MapTable.graph_iff, h]

/-- A witness name is an independent primitive choice, while its correspondences
are recovered on all incoming graphs. -/
def named (C : Type u) [Category.{v} C] : Fields.{u,v,max u v} C :=
  ⟨Rows.point C, probes⟩

variable (p : Fields.{u,v,w} C) (J : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{k,j})
  (q : ∀ x : C, Fields.{j,k,l} (J.obj ⟨Opposite.op x⟩))

/-- First assemble the base, then choose the witness at precisely that base.
The target of a witness arrow also depends on the recovered comparison. -/
def dependent : Fields.{max u j,max v k,max w l} (Pseudofunctor.CoGrothendieck J) where
  objects := (p.objects.next fun x => (q x).objects).pack
    { toFun := fun a => ⟨a.1, a.2⟩
      invFun := fun a => ⟨a.base, a.fiber⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  arrows a b := ((p.arrows a.base b.base).next fun g =>
    (q a.base).arrows a.fiber ((J.map g.op.toLoc).toFunctor.obj b.fiber)).pack
    { toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun f => ⟨f.base, f.fiber⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Graph tables in both directions, tested after the dependent reindexing. -/
def decorated : Fields.{max u j,max v k,max w j k} (Core (Pseudofunctor.CoGrothendieck J)) :=
  (p.dependent J (fun x => named (J.obj ⟨Opposite.op x⟩))).core

/-- The base component of the forward comparison reads the actual underlying square. -/
theorem base_value (x y : Core (Pseudofunctor.CoGrothendieck J))
    (t : ((p.decorated J).arrows x y).Data) :
    (((p.decorated J).arrows x y).assemble t).iso.hom.base =
      (p.arrows x.of.base y.of.base).assemble t.val.1.1 := rfl

/-- The chosen witness comparison is determined over that very square, including
the case of several isomorphisms of the same witnesses. -/
theorem witness_value (x y : Core (Pseudofunctor.CoGrothendieck J))
    (t : ((p.decorated J).arrows x y).Data) :
    (((p.decorated J).arrows x y).assemble t).iso.hom.fiber =
      t.val.1.2.val.apply x.of.fiber (𝟙 _) := rfl

end SHIGURE.Reconstruction.Relative.Fields
