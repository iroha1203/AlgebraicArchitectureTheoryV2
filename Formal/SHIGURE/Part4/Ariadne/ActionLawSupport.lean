import Formal.SHIGURE.Part4.Ariadne.ActionLawData

/-! # Fixed and forbidden operations in the regular model of Proposition 11.5a -/

noncomputable section
namespace SHIGURE.Ariadne
open CategoryTheory Quiver
universe u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E} {x y z : V}

variable {K : Cells V}
variable {R : Selection p q X} {L : Layout K} {S T : Set L.Candidate} {H : Frame K R}

namespace ActionData
variable (R : Selection p q X) (L : Layout K) (S : Set L.Candidate)

/-- Evaluation at zero detects the two support constraints in (11.4). -/
theorem Pinned.support {op : ActiveOps R.A} (pinned : Pinned R L S op) :
    read R op ∈ L.C1 R S := by
  refine ⟨?_, ?_⟩
  · change L.P.cut1 R (read R op) = 0
    funext e
    exact (pinned.1 e.val e.property 0).trans (map_zero _)
  · intro e h
    exact (pinned.2 e h 0).trans (map_zero _)

/-- Conversely, equivariance recovers the whole prescribed linear map from its origin. -/
theorem pinned_iff (op : ActiveOps R.A) (he : (regular (R := R) op).Equivariant) :
    Pinned R L S op ↔ read R op ∈ L.C1 R S := by
  refine ⟨Pinned.support R L S, fun h => ?_⟩
  have linear (e : Edge V) (h0 : read R op e = 0) (b : R.A e.1) :
      op e b = R.edgeRho e b :=
    ((regular_equivariant_iff R op).mp he e b).trans
      ((congrArg (R.edgeRho e b + ·) h0).trans (add_zero _))
  exact ⟨fun e k => linear e (congrFun h.1 ⟨e, k⟩), fun e k => linear e.val (h.2 e k)⟩

/-- The affine realization preserves precisely the declared fixed and forbidden operations. -/
theorem affine_pinned_iff (h : R.C1) :
    Pinned R L S (affine R h) ↔ h ∈ L.C1 R S := by
  rw [pinned_iff R L S _ (affine_equivariant R h), read_affine]

end ActionData

/-- Preserving the marked origins is precisely the relative vertex condition. -/
theorem RegularMap.pointed_iff {op op' : ActiveOps R.A} (L : Layout K)
    (f : RegularMap R op op') : f.Pointed L ↔ f.offset ∈ L.P.rel0 R := by
  change _ ↔ L.P.cut0 R f.offset = 0
  exact ⟨fun h => funext fun x => h x.val x.property,
    fun h x hx => congrFun h ⟨x, hx⟩⟩

end SHIGURE.Ariadne
