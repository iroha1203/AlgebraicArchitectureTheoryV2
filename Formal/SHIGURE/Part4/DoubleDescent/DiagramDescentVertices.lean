import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentData

/-! # Recovering diagrams one vertex and one edge at a time in Theorem 10.8

## Implementation notes

Each vertex uses the prescribed lift, which can come from either order.
Identities and composition on ordinary edges use faithfulness through
the reconstruction functor. Its local identification has a separate
naturality equation for every edge.
-/

noncomputable section
namespace SHIGURE.DiagramDescent
open CategoryTheory ConstrainedChanges Reconstruction
universe u v w t i j k l
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J] {K : Type k} [Category.{l} K]
  (ι : K ⥤ J) (d : K ⥤ A) (R : A ⥤ B)
variable {R} [R.Full] [R.Faithful] (U : ∀ X, Lift R X)

/-- A local diagram and its vertex identifications determine an actual global functor. -/
def vertices (D : J ⥤ B) : J ⥤ A := D ⋙ Reconstruction.functor U

/-- The chosen vertex identifications compare entire diagrams. -/
def vertexIso (D : J ⥤ B) : vertices U D ⋙ R ≅ D :=
  NatIso.ofComponents (fun j => (U (D.obj j)).localIso)
    (fun {x y} f => (U (D.obj x)).comm (U (D.obj y)) (D.map f))

/-- The formula on an arbitrary, possibly noninvertible edge of the local diagram. -/
theorem edge (D : J ⥤ B) {x y : J} (f : x ⟶ y) :
    R.map ((vertices U D).map f) ≫ (U (D.obj y)).localIso.hom =
      (U (D.obj x)).localIso.hom ≫ D.map f :=
  (U (D.obj x)).comm (U (D.obj y)) (D.map f)

/-- A lift in the groupoid of diagrams, with the prescribed local identification. -/
def liftDiagram (D : Core (J ⥤ B)) : Lift (diagrams J R) D :=
  ⟨⟨vertices U D.of⟩, Core.isoMk (vertexIso U D.of)⟩

end SHIGURE.DiagramDescent
