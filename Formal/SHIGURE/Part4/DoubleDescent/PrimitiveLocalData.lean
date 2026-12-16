import Formal.SHIGURE.Part3.ConstrainedChanges.AdmissibleRules

/-! # Primitive semantic records for Definition 10.7

## Implementation notes

The record is an ordinary diagram before the selected equations are
imposed. In particular the indexing category can be the path category
of primitive declarations. Two paths to be tested for equality need not
be identified there. A chosen witness is a named edge, not a proposition
that some map exists. A source or target is a distinguished vertex,
and the state map and operation maps are further edges. Comparisons
are natural isomorphisms, so all occurrences of a witness are transported
by the same components.
-/

noncomputable section
namespace SHIGURE.PrimitiveLocal
open CategoryTheory ConstrainedChanges
universe u v w t i j
variable {A : Type u} [Category.{v} A] {B : Type w} [Category.{t} B]
  {J : Type i} [Category.{j} J]

/-- Raw diagrams with all component comparisons, including those on witnesses. -/
abbrev Record (J : Type i) [Category.{j} J] (A : Type u) [Category.{v} A] :=
  Core (J ⥤ A)

/-- A list of required path equalities and edges required to be isomorphisms.
No finiteness is required of either family. -/
structure Tests (J : Type i) [Category.{j} J] where
  /-- Includes path equations for operations, fixed maps and chosen factorizations. -/
  equation : ∀ {x y : J}, (x ⟶ y) → (x ⟶ y) → Prop
  /-- Marks edges that are to be identifications. -/
  identification : ∀ {x y : J}, (x ⟶ y) → Prop

/-- The semantic predicate tests all the concrete data independently of syntax. -/
def accepts (H : Tests J) (P : J → ObjectProperty A) : ObjectProperty (Record J A) :=
  fun X => (∀ j, P j (X.of.obj j)) ∧
    (∀ {x y} (f g : x ⟶ y), H.equation f g → X.of.map f = X.of.map g) ∧
    (∀ {x y} (f : x ⟶ y), H.identification f → IsIso (X.of.map f))

/-- A specified factorization is a test on the given witness edges. -/
theorem factorization {H : Tests J} {P : J → ObjectProperty A} {X : Record J A}
    (h : accepts H P X) {x y z : J} (f : x ⟶ y) (g : y ⟶ z) (k : x ⟶ z)
    (req : H.equation (f ≫ g) k) :
    X.of.map f ≫ X.of.map g = X.of.map k :=
  (X.of.map_comp f g).symm.trans (h.2.1 _ _ req)

end SHIGURE.PrimitiveLocal
