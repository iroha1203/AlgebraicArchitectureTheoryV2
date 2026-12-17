import Formal.SHIGURE.Part4.Ariadne.PinFrameDefect
import Formal.SHIGURE.Part4.Ariadne.AffineLawRepair

/-! # The actual shared value used in Proposition 11.10 -/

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

/-- The concrete operation on each edge of the shared repair. -/
def operation (e : Edge V) : A ≃ᵃ[k] A := p.op e

/-- Read every coordinate, including zero coordinates on fixed edges. -/
def value (e : Edge V) : A := label L R e.2.1 (p.coord e)

/-- The actual operation is the translation of its reference
by the value read on that edge. -/
theorem operation_eq (e : Edge V) :
    operation D L R c align p e = shift k (value D L R c align p e) * R e := by
  apply AffineEquiv.ext
  intro a
  change (show A ≃ᵃ[k] A from p.op e) a = label L R e.2.1 (p.coord e) + R e a
  rw [repair_apply, add_comm _ (label L R e.2.1 (p.coord e)), evaluate (R e) a]

/-- The point environment reads zero on every fixed edge. -/
theorem value_fixed (e : Edge V) (h : e ∈ D.P.edges) :
    value D L R c align p e = 0 := by
  change label L R e.2.1 (p.coord e) = 0
  rw [repair_coord, p.fixed e h, base, sub_self]

/-- The reference operation on a fresh edge is exactly the
operation of the input repair on the corresponding old edge. -/
theorem copy_operation (e : Free D) :
    reference D R (value D L R c align p) (copy D e) = operation D L R c align p e.val := by
  rw [reference_copy, operation_eq]

end SHIGURE.Ariadne.Pin
