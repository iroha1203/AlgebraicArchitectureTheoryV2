import Formal.SHIGURE.Part4.Ariadne.ReferenceFaces

/-! # The presentation data used by repair in Theorem 11.9

## Implementation notes

Keep the vertex, edge and face bijections. The two paths and
the comparison of a face are packaged with their endpoints so
one equality can compare them after renaming, without fixing the
vertex type. The definition of a repair does not involve scripts
or three-cells, so their bijections are unnecessary here.
-/

noncomputable section
namespace SHIGURE.Ariadne.Rename
open CategoryTheory
universe u v w t i j m n r s u' v' r' s'
variable {E : Type w} [Category.{t} E] {B : Type i} [Category.{j} B]
  {D : Type m} [Category.{n} D] {p : E ⥤ B} {q : B ⥤ D}
variable {V : Type u} [Quiver.{v} V] {W : Type u'} [Quiver.{v'} W]
  {X : V → E} {Y : W → E} {x y : V} {x' y' : W}
  {K : Cells.{u,v,r,s} V} {K' : Cells.{u',v',r',s'} W}
  {R : Selection p q X} {T : Selection p q Y} {H : Frame K R} {H' : Frame K' T}

/-- The underlying renaming of a quiver, including parallel edges. -/
structure Names (V : Type u) [Quiver.{v} V] (W : Type u') [Quiver.{v'} W] where
  /-- The vertex names. -/
  vertex : V ≃ W
  /-- At each pair of endpoints the individual edges have distinct names. -/
  edge : ∀ x y, (x ⟶ y) ≃ (vertex x ⟶ vertex y)

/-- Realize the renaming as a prefunctor for mapping paths. -/
def Names.graph (n : Names V W) : V ⥤q W where
  obj := n.vertex
  map {x y} := n.edge x y

/-- The induced bijection on all named edges. -/
def Names.edges (n : Names V W) : Edge V ≃ Edge W :=
  Equiv.sigmaCongr n.vertex fun x => Equiv.sigmaCongr n.vertex (n.edge x)

/-- The two paths and the specified comparison on their common target. -/
abbrev FaceData (X : V → E) :=
  Σ x y : V, Quiver.Path x y × Quiver.Path x y × (X y ⟶ X y)

/-- Extract the data of a face with its endpoints. -/
def faceData (H : Frame K R) (f : K.F) : FaceData X :=
  ⟨K.src f, K.tgt f, K.left f, K.right f, arrow (H.compare f)⟩

/-- Rename the paths of a face and conjugate its comparison. -/
def carry (n : Names V W) (j : ∀ x, X x ≅ Y (n.vertex x)) (b : FaceData X) : FaceData Y :=
  ⟨n.vertex b.1, n.vertex b.2.1, n.graph.mapPath b.2.2.1, n.graph.mapPath b.2.2.2.1,
    (j b.2.1).inv ≫ b.2.2.2.2 ≫ (j b.2.1).hom⟩

/-- Read all the renamed data on a specified face. -/
theorem carry_face (n : Names V W) (j : ∀ x, X x ≅ Y (n.vertex x)) (H : Frame K R) (f : K.F) :
    carry n j (faceData H f) =
      ⟨n.vertex (K.src f), n.vertex (K.tgt f), n.graph.mapPath (K.left f),
        n.graph.mapPath (K.right f), (j (K.tgt f)).inv ≫ arrow (H.compare f) ≫
          (j (K.tgt f)).hom⟩ := rfl

/-- The primitive conditions of Theorem 11.9 on a proposed naming
and family of isomorphisms. No conditions on repairs are imposed. -/
structure Compatible (H : Frame K R) (H' : Frame K' T) (names : Names V W)
    (j : ∀ x, X x ≅ Y (names.vertex x)) (face : K.F ≃ K'.F) : Prop where
  /-- The original operations commute. -/
  original : ∀ a : Edge V, R.original a ≫ (j a.2.1).hom =
    (j a.1).hom ≫ T.original (names.edges a)
  /-- The reference operations commute. -/
  base : ∀ a : Edge V, R.base a ≫ (j a.2.1).hom =
    (j a.1).hom ≫ T.base (names.edges a)
  /-- Both paths and the specified comparison agree under the renaming. -/
  compare : ∀ f, carry names j (faceData H f) = faceData H' (face f)

/-- The primitive comparison of Theorem 11.9 through dimension two.
The two levels below the given object isomorphisms use their images
under the two projections of the same tower. -/
structure Comparison (H : Frame K R) (H' : Frame K' T) where
  /-- Vertex and edge bijections. -/
  names : Names V W
  /-- The actual object isomorphisms. -/
  j : ∀ x, X x ≅ Y (names.vertex x)
  /-- The face names. -/
  face : K.F ≃ K'.F
  /-- Compatibility checked only on the generators. -/
  valid : Compatible H H' names j face

end SHIGURE.Ariadne.Rename
