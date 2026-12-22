import Formal.SHIGURE.Part7.LocalReconstruction.RelativeCoefficientFields

/-! # Graph blocks for the coefficient family (Setting 22.4)

## Implementation notes

The first block names the categories supplied by the chosen mode.
It does not identify equivalent names. The next blocks give all
transport functors and the two directions of every comparison by
graphs. In particular the local coherence tests concern the chosen
comparison maps, even for an identity arrow of the base.
-/

noncomputable section

universe b h v u

namespace SHIGURE.Reconstruction.Relative.CoefficientFields

open CategoryTheory Geometry

/-- Transport functors as arrows in Cat, with the same object and map slots. -/
def arrows (X Y : Cat.{v,u}) : Rows (X ⟶ Y) :=
  (functorRows X Y).pack
    { toFun := Functor.toCatHom
      invFun := Cat.Hom.toFunctor
      left_inv _ := rfl
      right_inv _ := rfl }

/-- Natural isomorphisms as invertible two-cells, retaining both directions. -/
def cells {X Y : Cat.{v,u}} (F G : X ⟶ Y) : Rows (F ≅ G) :=
  (naturalRows F.toFunctor G.toFunctor).pack
    { toFun := Cat.Hom.isoMk
      invFun := Cat.Hom.toNatIso
      left_inv _ := rfl
      right_inv _ := rfl }

variable (U : Type b) [Category.{h} U]

/-- All graph blocks with checks, indexed over the entire joint base. -/
def tables : Rows (Pseudofunctor (LocallyDiscrete U) Cat.{v,u}) :=
  let maps := fun X : U → Cat.{v,u} => Rows.family fun a => Rows.family fun b =>
    Rows.family fun _ : a ⟶ b => arrows (X a) (X b)
  let unit := fun (X : U → Cat.{v,u}) (p : Maps X) =>
    Rows.family fun a => cells (p a a (𝟙 a)) (𝟙 (X a))
  let comp := fun (X : U → Cat.{v,u}) (p : Maps X) =>
    Rows.family fun a => Rows.family fun b => Rows.family fun c =>
      Rows.family fun f : a ⟶ b => Rows.family fun g : b ⟶ c =>
      cells (p a c (f ≫ g)) (p a b f ≫ p b c g)
  ((Rows.entries (fun _ : U => Cat.{v,u})).next
    (V := fun X => Σ p : Maps X, {e : Cells p // Valid p e}) fun X =>
    (maps X).next (V := fun p => {e : Cells p // Valid p e}) fun p =>
      ((unit X p).pair (comp X p)).check (Valid p)).pack (equivalence U)

variable (t : (tables.{b,h,v,u} U).Data)

/-- The chosen fiber category is read with its actual name. -/
theorem category_entry (a : U) : ((tables U).assemble t).obj ⟨a⟩ = t.1.value a := rfl

/-- Reindexing is given by the object and arrow graphs of the transport block. -/
theorem functor_entry {a b : U} (f : a ⟶ b) :
    (((tables U).assemble t).map f.toLoc).toFunctor = (t.2.1 a b f).assemble := rfl

/-- Each unit is exactly the isomorphism recovered in the first comparison block. -/
theorem unit_entry (a : U) :
    Cat.Hom.toNatIso (((tables U).assemble t).mapId ⟨a⟩) =
      (t.2.2.val.1 a).assemble := rfl

/-- Each compositor is recovered from the second comparison block, including
its inverse and all naturality equations. -/
theorem comp_entry {a b c : U} (f : a ⟶ b) (g : b ⟶ c) :
    Cat.Hom.toNatIso (((tables U).assemble t).mapComp f.toLoc g.toLoc) =
      (t.2.2.val.2 a b c f g).assemble := rfl

end SHIGURE.Reconstruction.Relative.CoefficientFields
