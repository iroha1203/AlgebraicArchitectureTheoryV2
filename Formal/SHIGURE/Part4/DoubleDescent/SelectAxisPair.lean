import Formal.SHIGURE.Part4.DoubleDescent.ManyAxesResidual
import Formal.SHIGURE.Part4.DoubleDescent.InterchangeTranspose
import Mathlib.CategoryTheory.Products.Basic

/-! # Both orientations of an incident face in Theorem 10.6

## Implementation notes

The unsplit data test all distinct ordered pairs. When we select an
axis the two orders can use different presentations of the common
restriction. Keep both by taking the product with the transpose of
the reverse face. For the usual inverse exchanges the two tests are
equivalent by transposition alone.
-/

noncomputable section
namespace SHIGURE.Transition.Face
open CategoryTheory
universe w u v a b c d e f g h l m
variable {C : Type u} [Category.{v} C] {D : Type a} [Category.{b} D]
  {E : Type c} [Category.{d} E] {H : Type e} [Category.{f} H]
  {J : Type g} [Category.{h} J] {p q : C ⥤ D} {r s : C ⥤ E}

/-- Pair two comparisons on the same source category. -/
def pairIso {F G : C ⥤ H} {R S : C ⥤ J} (e : F ≅ G) (d : R ≅ S) :
    F.prod' R ≅ G.prod' S where
  hom := NatTrans.prod' e.hom d.hom
  inv := NatTrans.prod' e.inv d.inv
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

variable (K : Face p q r s H) (L : Face r s p q J)

/-- Keep both orientations with the selected axis first. -/
def incident : Face p q r s (H × J) where
  p' := K.p'.prod' L.r'
  q' := K.q'.prod' L.s'
  r' := K.r'.prod' L.p'
  s' := K.s'.prod' L.q'
  left := ⟨pairIso K.left.src L.left.src.symm, pairIso K.left.tgt L.right.src.symm⟩
  right := ⟨pairIso K.right.src L.left.tgt.symm, pairIso K.right.tgt L.right.tgt.symm⟩

/-- The mixed condition on the product recovers the original two tests. -/
theorem incident_iff {X : C} (θ : p.obj X ≅ q.obj X) (η : r.obj X ≅ s.obj X) :
    (K.incident L).grid.Mixed θ η ↔ K.grid.Mixed θ η ∧ L.grid.Mixed η θ := by
  rw [L.grid.mixed_iff_transpose]
  constructor
  · intro h
    exact ⟨congrArg (CategoryTheory.Prod.fst H J).map h, congrArg (CategoryTheory.Prod.snd H J).map h⟩
  · rintro ⟨h, k⟩
    exact CategoryTheory.Prod.hom_ext h k

end SHIGURE.Transition.Face
