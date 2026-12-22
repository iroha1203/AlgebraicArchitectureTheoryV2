import Formal.SHIGURE.Part7.LocalReconstruction.GeometryRows
import Formal.SHIGURE.Part7.LocalReconstruction.RelativeDiagramGraphs

/-! # Primitive comparison tables over the joint base (Setting 22.4)

## Implementation notes

First recover all vertex functors on objects and arrows. For each base
arrow the result specifies the endpoints of an independent family of
inverse graphs. Naturality is tested on those graphs. The remaining
equations refer to the given unit and compositor of each coefficient
family. In particular the rule comparison need not be strict.
-/

noncomputable section

universe b h v u w z

namespace SHIGURE.Reconstruction.Relative

open CategoryTheory CategoryTheory.Pseudofunctor ConstrainedChanges Geometry

/-- The primitive graph format of a functor. -/
def functorRows (X : Type u) [Category.{v} X] (Y : Type w) [Category.{z} Y] :
    Rows (X ⥤ Y) :=
  ⟨FunctorTables X Y, FunctorTables.equivalence.symm⟩

/-- Pointwise inverse graphs tested along all arrows. -/
def naturalRows {X : Type u} [Category.{v} X] {Y : Type w} [Category.{z} Y] (F G : X ⥤ Y) :
    Rows (F ≅ G) :=
  ⟨NaturalTables F G, NaturalTables.equivalence.symm⟩

namespace ComparisonFields

variable {U : Type b} [Category.{h} U]
  (F : Pseudofunctor (LocallyDiscrete U) Cat.{v,u})
  (G : Pseudofunctor (LocallyDiscrete U) Cat.{z,w})

/-- The actual functors assembled from the graphs at each vertex. -/
abbrev Vertices := ∀ a : U, F.obj ⟨a⟩ ⥤ G.obj ⟨a⟩

/-- At a base arrow the graph goes from transporting then reading to
reading then transporting. Both directions of this graph are retained. -/
abbrev Edges (p : Vertices F G) :=
  ∀ (a b : U) (τ : a ⟶ b), (F.map τ.toLoc).toFunctor ⋙ p b ≅ p a ⋙ (G.map τ.toLoc).toFunctor

/-- Test the two coherence equations of the comparison on the assembled entries. -/
structure Coherent (p : Vertices F G) (e : Edges F G p) : Prop where
  /-- The identity lift agrees with the two given units. -/
  unit : ∀ a (x : F.obj ⟨a⟩), (e a a (𝟙 a)).hom.app x ≫
    (Cat.Hom.toNatIso (G.mapId ⟨a⟩)).hom.app ((p a).obj x) =
      (p a).map ((Cat.Hom.toNatIso (F.mapId ⟨a⟩)).hom.app x)
  /-- The two successive reindexings compare by the given compositor. -/
  comp : ∀ {a b c : U} (τ : a ⟶ b) (σ : b ⟶ c) (x : F.obj ⟨a⟩),
    (e a c (τ ≫ σ)).hom.app x ≫
        (Cat.Hom.toNatIso (G.mapComp τ.toLoc σ.toLoc)).hom.app ((p a).obj x) =
      (p c).map ((Cat.Hom.toNatIso (F.mapComp τ.toLoc σ.toLoc)).hom.app x) ≫
        (e b c σ).hom.app ((F.map τ.toLoc).toFunctor.obj x) ≫
        (G.map σ.toLoc).toFunctor.map ((e a b τ).hom.app x)

/-- Package precisely the two levels of graphs passing the comparison tests. -/
def comparison :
    (Σ p : Vertices F G, {e : Edges F G p // Coherent F G p e}) ≃ FamilyComparison F G where
  toFun x :=
    { app := x.1
      naturality := fun τ => x.2.val _ _ τ
      unit := x.2.property.unit
      composition := x.2.property.comp }
  invFun A := ⟨A.app, fun _ _ τ => A.naturality τ, A.unit, A.composition⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Independent tables over every input and every arrow between inputs. -/
def tables : Rows (FamilyComparison F G) :=
  let p := Rows.family fun a : U => functorRows (F.obj ⟨a⟩) (G.obj ⟨a⟩)
  let e := fun f : Vertices F G =>
    Rows.family fun a => Rows.family fun b => Rows.family fun τ : a ⟶ b =>
      naturalRows ((F.map τ.toLoc).toFunctor ⋙ f b) (f a ⋙ (G.map τ.toLoc).toFunctor)
  (p.next (V := fun f => {d : Edges F G f // Coherent F G f d})
    (fun f => (e f).check (Coherent F G f))).pack (comparison F G)

/-- Recover the vertex map at every input, on all objects and arrows. -/
theorem vertex (t : (tables F G).Data) (a : U) :
    ((tables F G).assemble t).app a = (t.1 a).assemble := rfl

/-- Recover both directions of the comparison at each base arrow. -/
theorem edge (t : (tables F G).Data) {a b : U} (τ : a ⟶ b) :
    ((tables F G).assemble t).naturality τ = (t.2.val a b τ).assemble := rfl

/-- The component β is obtained from the original two slots at this record. -/
theorem edge_pair (t : (tables F G).Data) {a b : U} (τ : a ⟶ b) (x : F.obj ⟨a⟩) :
    let β := ((tables F G).assemble t).naturality τ
    ((t.2.val a b τ).entries.value x).val = (β.hom.app x, β.inv.app x) := rfl

end ComparisonFields

end SHIGURE.Reconstruction.Relative
