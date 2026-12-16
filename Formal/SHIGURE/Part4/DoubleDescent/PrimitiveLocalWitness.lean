import Formal.SHIGURE.Part4.DoubleDescent.PrimitiveLocalLocality
import Formal.SHIGURE.Part4.DoubleDescent.DiagramDescentVertices

/-! # Chosen factorization and inverse witnesses in Definition 10.7

## Implementation notes

The data include the entire compatible diagram on the cover.
The constructors use the specified vertex reconstructions and the
actual local witness arrow. No rule chooses a global factorization from
a proposition about the existence of individual local ones.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]
open Reconstruction
variable (H : Tests J) (R : A ⥤ B) [R.IsEquivalence]
  (P : J → ObjectProperty A) (Q : J → ObjectProperty B)
  (detect : ∀ j X, P j X ↔ Q j (R.obj X))
  (stable : ∀ j {X Y}, (X ≅ Y) → Q j X → Q j Y)
  (U : ∀ X, Lift R X) {X : Record J B} (h : accepts H Q X)

include detect stable h in
/-- A specified pair of factors descends with its composite and local identifications. -/
theorem witness {x y z : J} (f : x ⟶ y) (g : y ⟶ z) (k : x ⟶ z)
    (req : H.equation (f ≫ g) k) :
    let D := DiagramDescent.vertices U X.of
    D.map f ≫ D.map g = D.map k ∧
      R.map (D.map g) ≫ (U (X.of.obj z)).localIso.hom =
        (U (X.of.obj y)).localIso.hom ≫ X.of.map g := by
  have hd := ((locality H R P Q detect stable).recovered
    (DiagramDescent.liftDiagram U X)).mpr h
  exact ⟨factorization hd f g k req, DiagramDescent.edge U X.of g⟩

include detect stable h in
/-- A recorded left inverse is itself descended, and the original splitting
equation holds on the reconstructed diagram. -/
theorem split {x y : J} (f : x ⟶ y) (g : y ⟶ x)
    (req : H.equation (f ≫ g) (𝟙 x)) :
    let D := DiagramDescent.vertices U X.of
    D.map f ≫ D.map g = 𝟙 (D.obj x) :=
  (witness H R P Q detect stable U h f g (𝟙 x) req).1.trans
    ((DiagramDescent.vertices U X.of).map_id _)

end SHIGURE.PrimitiveLocal
