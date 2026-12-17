import Formal.SHIGURE.Part4.Ariadne.ParameterBlockTarget
import Formal.SHIGURE.Part4.Ariadne.ParameterLawLocusExample

/-! # A parameter test on a whole closed presentation in Theorem 11.11 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineFamily
open Quiver AffineTower
universe u v w t i r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]
  {P : Type i} [AddCommGroup P] [Module k P]
  {V : Type w} [Quiver.{t} V] {x y z : V} (L : Edge V → (A ≃ᵃ[k] A))
  (M : Edge V → (A ≃ₗ[k] A)) (d : Edge V → (P →ᵃ[k] A)) (v : P)
  (K : Cells.{w,t,r,s} V) (c : K.F → (P →ᵃ[k] A))

namespace Loops
open CellExample

/-- The two loops and their comparison are all fixed. -/
def fixedLayout : Layout cells where
  P := Closed.whole cells
  candidates := ∅
  outside := fun _ h => False.elim h

/-- The origin violates the fixed law. At the unique admissible
parameter one, the ambient formula gives the actual signed target
without taking that parameter as a new origin. -/
theorem shifted_target (k : Type u) [Field k] :
    let g := AffineMap.id k k - AffineMap.const k k 1
    0 ∉ parameters k g ∧ ∃ p : parameters k g, p.val = 1 ∧
      rhs (unit k) (fun _ => 0) cells (fun _ => g) fixedLayout (Closed.whole cells) p.val =
        Space.target k fixedLayout.P (Closed.whole cells)
          (realize (fun _ => 1) (unit k) (fun _ => 0) cells (fun _ => g) fixedLayout.P p)
          (realize_laws (fun _ => 1) (unit k) (fun _ => 0) cells (fun _ => g) fixedLayout.P p).2 := by
  intro g
  have h : parameters k g = {1} := translated k
  refine ⟨by rw [h]; exact zero_ne_one, ⟨1, by rw [h]; rfl⟩, rfl, ?_⟩
  exact rhs_eq (fun _ => 1) (unit k) (fun _ => 0) cells (fun _ => g)
    fixedLayout (Closed.whole cells) ⟨1, by change 1 ∈ parameters k g; rw [h]; rfl⟩

end Loops

end SHIGURE.Ariadne.AffineFamily
