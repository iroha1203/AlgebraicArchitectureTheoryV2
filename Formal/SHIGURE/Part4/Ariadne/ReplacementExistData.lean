import Formal.SHIGURE.Part4.Ariadne.ReplacementPairIso
import Formal.SHIGURE.Part4.Ariadne.PinContextJoin

/-! # Shared relations of a closed cover in Corollary 11.25 -/

noncomputable section
namespace SHIGURE.Ariadne.Replacement
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {K : Cells.{u,v,s,r} V}
  (L : Layout K) {R : Selection p q X} (H : Frame K R) (S : Set L.Candidate) (U W : Closed K)
  (c : Closed.Covers (Mayer.pieces U W))
universe a
variable {T : Type a} (f : LocalRepair H L.P (U.inter W) → T)

/-- Restrict an allowed internal repair to the declared shared values. -/
def inside (x : StrictPair.allowed (values L H U) S) : T :=
  f ((Patch.restrict H L.P (U.inter_left W)).obj x.val)

/-- Restrict an allowed external repair to the same values. -/
def exterior (x : StrictPair.allowed (values L H W) S) : T :=
  f ((Patch.restrict H L.P (U.inter_right W)).obj x.val)

include c in
/-- Global existence is the intersection test of Proposition 11.10.
The value map must distinguish the retained operations, with no
assumption that either piece extends every shared value. -/
theorem exists_iff (hf : Function.Injective f) :
    Nonempty (Repair H L S) ↔
      (Set.range (inside L H S U W f) ∩ Set.range (exterior L H S U W f)).Nonempty := by
  constructor
  · rintro ⟨a⟩
    let b := (project L H S U W).obj a
    exact ⟨_,⟨⟨b.left,b.internal⟩,rfl⟩,⟨⟨b.right,b.external⟩,congrArg f b.same.symm⟩⟩
  · rintro ⟨t,⟨x,hx⟩,⟨y,hy⟩⟩
    let b : Pairs L H S U W :=
      ⟨x.val,y.val,x.property,y.property,hf (hx.trans hy.symm)⟩
    exact ⟨back _ (objects L H S U W c) b⟩

end SHIGURE.Ariadne.Replacement
