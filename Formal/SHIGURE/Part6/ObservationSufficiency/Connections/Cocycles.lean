import Formal.SHIGURE.Part6.ObservationSufficiency.Connections.Sections

/-! # Isomorphisms between restrictions of sections

Section 20.5, after Problem 20.12. The underlying solution on each overlap
still remembers its input identification, and the cocycle equation is
preserved and reflected on every triple intersection.
-/

universe c c' u j d d' v k

noncomputable section

namespace SHIGURE.SolutionFamily.Sections

open CategoryTheory CategoryTheory.Limits ConstrainedChanges

variable {C : Type c} [Category.{d} C] {C' : Type c'} [Category.{d'} C']
  {U : Type u} [Category.{v} U] {J : Type j} [Category.{k} J]
  {p : C ⥤ U} {p' : C' ⥤ U} (L : C ⥤ C') (e : L ⋙ p' ≅ p)
variable (b : J ⥤ U)

/-- Restrict a section along a map of index categories, for instance
from a covering piece to an overlap. -/
def restrict {I : Type*} [Category* I] (i : I ⥤ J) (s : Over p b) :
    Over p (i ⋙ b) :=
  endpointFiberObj _ _ (i ⋙ s.fst)
    (Functor.associator i s.fst p ≪≫ Functor.isoWhiskerLeft i s.iso)

/-- The restricted solution diagram is the composite. -/
theorem restrict_fst {I : Type*} [Category* I] (i : I ⥤ J) (s : Over p b) :
    (restrict b i s).fst = i ⋙ s.fst := rfl

/-- The same comparison at the same index is used whether the
restriction is taken before or after the change of family. -/
def restrictIso {I : Type*} [Category* I] (i : I ⥤ J) (s : Over p b) :
    (transport L e (i ⋙ b)).obj (restrict b i s) ≅
      restrict b i ((transport L e b).obj s) := by
  refine CategoricalPullback.mkIso (Functor.associator i s.fst L) (Iso.refl _) ?_
  ext a
  simp [restrict, transport, compareFiber, pullbackMap, diagramIso]

/-- The restriction comparison is the usual associator on diagrams. -/
theorem restrictIso_fst {I : Type*} [Category* I] (i : I ⥤ J) (s : Over p b) :
    (restrictIso L e b i s).hom.fst = (Functor.associator i s.fst L).hom := rfl

variable [L.IsEquivalence]

/-- All choices of isomorphism on the overlap correspond. -/
def overlap (x y : Over p b) :
    (x ≅ y) ≃ ((transport L e b).obj x ≅ (transport L e b).obj y) :=
  (equivalence L e b).fullyFaithfulFunctor.isoEquiv

/-- Each overlap isomorphism is transported by the same functor. -/
theorem overlap_apply {x y : Over p b} (i : x ≅ y) :
    overlap L e b x y i = (transport L e b).mapIso i := rfl

/-- On the common restriction to three pieces the comparison is a
cocycle exactly when its image is a cocycle. -/
theorem cocycle_iff {x y z : Over p b} (i : x ≅ y) (j : y ≅ z) (k : x ≅ z) :
    ((overlap L e b x y i) ≪≫ (overlap L e b y z j) = overlap L e b x z k) ↔
      i ≪≫ j = k := by
  rw [← (overlap L e b x z).injective.eq_iff (a := i ≪≫ j) (b := k)]
  simp only [overlap_apply, Functor.mapIso_trans]

end SHIGURE.SolutionFamily.Sections
