import Formal.SHIGURE.Part4.FragmentsGlobalization.ExhaustionStages
import Formal.SHIGURE.Part4.Ariadne.PieceAction

/-! # Face defects and the signed equation on an infinite presentation -/

noncomputable section
namespace SHIGURE.Exhaustion
universe u v w t r z
open CategoryTheory Quiver Ariadne Ariadne.LocalKernel
universe i j m n s
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
variable (c : Cover K) (H : Frame K R)

/-- Corrected face comparisons are exactly the projected sums
of the original defect and the differential. -/
theorem defect (a : ℕ) (h : R.C1) (f : (c.part a).faces) (d : R.A (K.tgt f.val)) :
    Operations.path ((c.part a).adjusted R ((c.part a).cut1 R h)) (K.left f.val) ≫
        arrow (H.compare f.val) =
      Operations.path ((c.part a).adjusted R ((c.part a).cut1 R h)) (K.right f.val) ≫ R.act d ↔
    d = (H.delta + R.d1 K h) f.val := by
  rw [(c.part a).adjusted_defect_iff H, (c.part a).d1_cut]
  rfl

/-- Testing every stage detects the original equation, even if
no single stage contains all faces. -/
theorem solved (h : R.C1) :
    (∀ f, Operations.path (R.adjusted h) (K.left f) ≫ arrow (H.compare f) =
      Operations.path (R.adjusted h) (K.right f)) ↔
    ∀ a, (c.part a).d1 R ((c.part a).cut1 R h) = -(c.part a).delta H := by
  rw [H.adjusted_iff]
  constructor
  · intro e a
    rw [(c.part a).d1_cut,e,map_neg]
    rfl
  · intro e
    funext f
    obtain ⟨a,p⟩ := c.faces f
    have m := e a
    rw [(c.part a).d1_cut] at m
    exact congrFun m ⟨f,p⟩

/-- The cocycle equation is tested on all three-cells, each seen at
some finite index. -/
theorem closed_iff :
    R.d2 K H.delta = 0 ↔ ∀ a, (c.part a).d2 R ((c.part a).delta H) = 0 := by
  have proj (a : ℕ) : (c.part a).d2 R ((c.part a).delta H) =
      (c.part a).cut3 R (R.d2 K H.delta) := (c.part a).d2_cut R H.delta
  constructor
  · intro e a
    rw [proj,e,map_zero]
  · intro e
    funext g
    obtain ⟨a,p⟩ := c.triples g
    exact congrFun ((proj a).symm.trans (e a)) ⟨g,p⟩

end SHIGURE.Exhaustion
