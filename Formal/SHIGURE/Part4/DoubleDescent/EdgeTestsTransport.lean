import Formal.SHIGURE.Part4.DoubleDescent.EdgeTestsData

/-! # Transport of the descent equations of Definition 10.2

## Implementation notes

The functor induced by each edge comparison supplies a commuting square
for every transition morphism. For an isomorphism, cancellation at the
initial vertex transports the diagonal equation and the equality of paths
on the triple intersection.
-/

noncomputable section
namespace SHIGURE.Transition
open CategoryTheory
universe u v w t a b c d u' v' w' t' a' b' c' d'
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  {U : Type a} [Category.{b} U] {T : Type c} [Category.{d} T]
  {p q : C ⥤ D}

/-- Restricting a transition morphism to an edge preserves its commuting square. -/
theorem Edge.naturality {x y : C ⥤ T} (L : Edge p q x y) {A B : Data p q} (f : A ⟶ B) :
    x.map f.app ≫ (L.pull B).hom = (L.pull A).hom ≫ y.map f.app :=
  (L.comparison.apply.map f).comm

/-- The unit and cocycle equations are preserved by isomorphisms of transition data. -/
theorem Tests.transport (L : Tests p q U T) {A B : Data p q} (e : A ≅ B) (h : L.valid A) :
    L.valid B := by
  haveI : IsIso e.hom.app := ((forget p q).mapIso e).isIso_hom
  constructor
  · apply (cancel_epi (L.vertex.map e.hom.app)).mp
    rw [L.diag.naturality e.hom, h.1, Category.id_comp, Category.comp_id]
  · apply (cancel_epi (L.start.map e.hom.app)).mp
    rw [← Category.assoc, L.first.naturality e.hom, Category.assoc,
      L.second.naturality e.hom, ← Category.assoc, h.2, L.outer.naturality e.hom]

end SHIGURE.Transition
