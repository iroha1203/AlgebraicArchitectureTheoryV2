import Formal.SHIGURE.Part4.DoubleDescent.FiniteOrderRecovery

/-! # Uniqueness and coherence for every finite descent order in Theorem 10.6

## Implementation notes

The recursive construction supplies the markings of the reconstructed
objects. The comparison is characterized on the original chart families
alone, since a map between descent data is determined by these components.
-/

noncomputable section
namespace SHIGURE.Transition.FiniteOrder.System
open CategoryTheory
universe w u v a b k
variable {A : Type a} [Category.{b} A] {State : Type w → Type k}
  (S : System.{w,u,v,a,b,k} A State) {I : Type w} [Finite I]
  (s : State I) (p q : Sequence I)

attribute [local instance] isEquivalence

/-- The unique comparison preserving the markings on every original chart. -/
theorem unique (X : (S.diagram s).Local) :
    ∃! e : (S.recover s p X).obj ≅ (S.recover s q X).obj,
      (S.diagram s).chartsOf.map ((S.restrict s).map e.hom) ≫
        (S.diagram s).chartsOf.map (S.recover s q X).localIso.hom =
      (S.diagram s).chartsOf.map (S.recover s p X).localIso.hom := by
  simp only [← Functor.map_comp, (S.diagram s).chartsOf.map_injective.eq_iff]
  exact (S.recover s p X).existsUnique_xi (S.recover s q X)

/-- The comparison is natural for all compatible local arrows. -/
def compare : Reconstruction.functor (S.recover s p) ≅ Reconstruction.functor (S.recover s q) :=
  Reconstruction.comparison _ _

/-- Its restriction realizes the local formula of Theorem 10.6. -/
theorem formula (X : (S.diagram s).Local) :
    (S.restrict s).map ((S.compare s p q).hom.app X) =
      (S.recover s p X).localIso.hom ≫ (S.recover s q X).localIso.inv :=
  Reconstruction.comparison_formula _ _ X

/-- The comparison respects any specified trivialization of the original data. -/
theorem fixed {X : (S.diagram s).Local} {Z : A} (α : X ≅ (S.restrict s).obj Z) :
    (S.compare s p q).hom.app X ≫ ((S.recover s q X).trivialization α).hom =
      ((S.recover s p X).trivialization α).hom :=
  Reconstruction.comparison_fixed _ _ α

/-- Any two paths of changes of order give the same natural isomorphism. -/
theorem independent (rs ps : List (Sequence I)) :
    via (S.recover s) p q rs = via (S.recover s) p q ps :=
  via_eq_via _ _ _ _ _

end SHIGURE.Transition.FiniteOrder.System
