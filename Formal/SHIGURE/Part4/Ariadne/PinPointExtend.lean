import Formal.SHIGURE.Part4.Ariadne.PinPointValue

/-! # Extending an actual repair to the point environment -/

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

/-- The specific frame requested by the shared repair in
Proposition 11.10. -/
abbrev pin := environment D L R c (value D L R c align p) align

/-- Use the repaired operation on both names, including
the copies of nonfixed but forbidden original edges. -/
def pairOp : Operations (fun _ : Node D => point k A) :=
  operations (source D (operation D L R c align p))

/-- The old path in the point environment computes exactly
the same repaired operation as the input path. -/
theorem pair_path (l : Path x y) :
    Operations.path (pairOp D L R c align p) ((embed D).path l) = Operations.path p.op l :=
  word_embed D (operation D L R c align p) _ (source_old D _) l

/-- All the laws on the actual operations hold on both kinds
of face. Fresh faces compare two copies of the same operation. -/
theorem pair_law (f : (shape D).F) :
    Operations.path (pairOp D L R c align p) ((shape D).left f) ≫
      arrow ((pin D L R c align p).compare f) =
    Operations.path (pairOp D L R c align p) ((shape D).right f) := by
  cases f with
  | inl f =>
    change Operations.path (pairOp D L R c align p) ((embed D).path (K.left f)) ≫
      arrow ((frame L R K c align).compare f) =
        Operations.path (pairOp D L R c align p) ((embed D).path (K.right f))
    rw [pair_path, pair_path]
    exact p.face f
  | inr e =>
    change shift k (0 : A) * (operation D L R c align p e.val * 1) =
      operation D L R c align p e.val * 1
    have h : shift k (0 : A) = 1 := AffineEquiv.ext fun x => zero_add x
    rw [h, one_mul]

end SHIGURE.Ariadne.Pin
