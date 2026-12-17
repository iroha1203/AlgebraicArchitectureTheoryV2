import Formal.SHIGURE.Part4.Ariadne.PinPointValue

/-! # The comparison and the forbidden copy in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)

/-- The shared correction values of a repair of the environment,
read on all the original edges. -/
def read (q : Repair (environment D L R c v align) (layout D) (scope D S)) (e : Edge V) :
    A := label (source D L) (reference D R v) (old D e).2.1 (q.coord (old D e))

/-- The actual face law enforces equality of the two operations. -/
theorem parallel (q : Repair (environment D L R c v align) (layout D) (scope D S))
    (e : Free D) : q.op (old D e.val) = q.op (copy D e) := by
  have h := q.face (Sum.inr e)
  change shift k (0 : A) * ((show A ≃ᵃ[k] A from q.op (old D e.val)) * 1) =
    (show A ≃ᵃ[k] A from q.op (copy D e)) * 1 at h
  have t : shift k (0 : A) = 1 := AffineEquiv.ext fun x => zero_add x
  rw [t, one_mul, mul_one, mul_one] at h
  exact h

/-- On a nonfixed edge, prohibition of the new candidate forces
the prescribed vector exactly. -/
theorem force (q : Repair (environment D L R c v align) (layout D) (scope D S))
    (e : Free D) : read D L R c v align q e.val = v e.val := by
  have h := q.forbidden (fresh D e) (forbidden D S e)
  change q.op (copy D e) = _ at h
  change label _ _ _ (q.coord (old D e.val)) = _
  rw [repair_coord, parallel D L R c v align q e, h, base]
  change reference D R v (copy D e) 0 - reference D R v (old D e.val) 0 = _
  rw [reference_copy, reference_old]
  exact add_sub_cancel_right _ _

end SHIGURE.Ariadne.Pin
