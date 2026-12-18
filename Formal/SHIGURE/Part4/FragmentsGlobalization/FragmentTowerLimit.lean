import Formal.SHIGURE.Part4.FragmentsGlobalization.FragmentTower

/-! # Reading the limit on the chosen cofinal sequence in Theorem 13.2 -/

noncomputable section
namespace SHIGURE.Fragments
universe u v w t r z
open CategoryTheory DeclarationContext StrictMatching
variable {P : PrimitivePresentation.{u}} {U V : DeclarationContext P}
variable {c : DeclarationCover U} [Preorder c.Index]
  (h : Filtered c) {a : ℕ → c.Index} (ha : Monotone a) (hs : ∀ i, ∃ n, i ≤ a n)

open Opposite
attribute [local instance] stageOrder

/-- The selection of stages as a monotone index change. -/
def selected : (stages h hs).Index →o c.Index where
  toFun n := a (ULift.down n)
  monotone' := fun ⟨i⟩ ⟨j⟩ p => ha (show i ≤ j from p)

/-- The levelwise functor and all the restriction maps are the
ones obtained by following the given sequence. -/
theorem tower_diagram :
    diagram (tower h ha hs) = (selected h ha hs).monotone.functor.op ⋙ diagram h := rfl

/-- The tower recovers precisely the same ordinary category. -/
def towerLimit : Limits.IsLimit (cone (tower h ha hs)) :=
  limit (tower h ha hs)

/-- The comparison between the limits uses the same global interpretation. -/
def reindex {s : Limits.Cone (diagram h)} (p : Limits.IsLimit s)
    {t : Limits.Cone (diagram (tower h ha hs))} (q : Limits.IsLimit t) : s.pt ≅ t.pt :=
  (comparison s p).symm ≪≫ comparison t q

/-- Its action is exactly selection on every object and arrow. -/
theorem reindex_at {s : Limits.Cone (diagram h)} (p : Limits.IsLimit s)
    {t : Limits.Cone (diagram (tower h ha hs))} (q : Limits.IsLimit t)
    (n : (stages h hs).Index) :
    (reindex h ha hs p q).hom ≫ t.π.app (op n) = s.π.app (op (selected h ha hs n)) := by
  apply (cancel_epi (comparison s p).hom).mp
  rw [reindex,Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← Category.assoc,
    Iso.hom_inv_id,Category.id_comp,comparison_at,comparison_at]

end SHIGURE.Fragments
