import Formal.SHIGURE.Part4.DoubleDescent.ProductNerveComparison

/-! # Simultaneous comparison on residual overlaps in Theorem 10.6

## Implementation notes

The remaining projections use the same chart functor, but the
restriction comparisons live on different overlap categories.
Assemble the given comparisons from their horizontal transition
squares so that no new choice of representatives intervenes.
-/

noncomputable section
namespace SHIGURE.Transition.Family
open CategoryTheory
universe w u v a b c d e f g h l m
variable {I : Type w} {E : I → Type c} [∀ i, Category.{d} (E i)]
  {H : I → Type e} [∀ i, Category.{f} (H i)] (p q : ∀ i, E i ⥤ H i)

/-- Assemble comparisons of all the transition objects, including the inverse maps. -/
def assembleIso {X Y : Raw p q}
    (α : ∀ i, (atIndex p q i).obj X ≅ (atIndex p q i).obj Y) : X ≅ Y :=
  isoMk (Pi.isoMk fun i => (forget (p i) (q i)).mapIso (α i))
    (funext fun i => (α i).hom.comm)

variable {A : Type g} [Category.{h} A]

/-- Pointwise natural comparisons of the transition objects give a natural comparison. -/
def assemble {F G : A ⥤ Raw p q}
    (e : ∀ i, F ⋙ atIndex p q i ≅ G ⋙ atIndex p q i) : F ≅ G :=
  NatIso.ofComponents (fun X => assembleIso p q (fun i => (e i).app X))
    (fun f => hom_ext (funext fun i => congrArg Hom.app ((e i).hom.naturality f)))

/-- On the underlying overlap maps this retains exactly the given comparisons. -/
theorem assemble_app {F G : A ⥤ Raw p q}
    (e : ∀ i, F ⋙ atIndex p q i ≅ G ⋙ atIndex p q i) (X : A) (i : I) :
    ((assemble p q e).hom.app X).app i = ((e i).hom.app X).app := rfl

end SHIGURE.Transition.Family
