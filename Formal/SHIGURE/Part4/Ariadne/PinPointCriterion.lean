import Formal.SHIGURE.Part4.Ariadne.PinPointValue

/-! # Testing permitted shared values in Proposition 11.10 -/

noncomputable section
namespace SHIGURE.Ariadne.Pin
open Quiver AffineTower CategoryTheory
universe u v w t r s i j
variable {V : Type u} [Quiver.{v} V]
variable {K : Cells.{u,v,r,s} V} (D : Layout K)
variable {k : Type w} [Field k] {A : Type t} [AddCommGroup A] [Module k A]
  (L R : Edge V → (A ≃ᵃ[k] A)) (c : K.F → A) (v : Edge V → A)
  (align : ∀ f, (word R (K.left f)).linear = (word R (K.right f)).linear)
variable {x y : V}
variable {S : Set D.Candidate} (p : Repair (frame L R K c align) D S)

/-- The reference followed by the specified vector at each target. -/
def applyValue (e : Edge V) : A ≃ᵃ[k] A := shift k (v e) * R e

/-- Encode the given vectors in the actual first projection kernel. -/
def encode : (selection L R).C1 := fun e => (label L R e.2.1).symm (v e)

/-- Applying the encoded cochain produces the requested operations. -/
theorem adjusted_encode :
    (selection L R).adjusted (encode L R v) = operations (applyValue R v) := by
  funext e
  change (selection L R).base e ≫
    (selection L R).act ((label L R e.2.1).symm (v e)) = _
  rw [base, action_symm]
  rfl

/-- A legal repair on the shared presentation is determined by
its actual correction vectors, including all fixed coordinates. -/
theorem value_injective :
    Function.Injective (value D L R c align (S := S)) := by
  intro a b h
  apply Repair.ext
  funext e
  exact (operation_eq D L R c align a e).trans
    ((congrArg (fun w => shift k w * R e) (congrFun h e)).trans
      (operation_eq D L R c align b e).symm)

/-- On the permitted shared values the operation test includes
both the fixed and the forbidden edges. -/
theorem value_laws :
    (∀ f, shift k (c f) * word (applyValue R (value D L R c align p)) (K.left f) =
      word (applyValue R (value D L R c align p)) (K.right f)) ∧
    (∀ e ∈ D.P.edges, value D L R c align p e = 0) ∧
    (∀ e : D.Candidate, e ∉ S → value D L R c align p e.val = 0) := by
  refine ⟨?_, value_fixed D L R c align p, ?_⟩
  · have h : applyValue R (value D L R c align p) = operation D L R c align p :=
      funext fun e => (operation_eq D L R c align p e).symm
    rw [h]
    exact p.face
  · intro e he
    change label _ _ _ (p.coord e.val) = 0
    rw [repair_coord, p.forbidden e he, base, sub_self]

end SHIGURE.Ariadne.Pin
