import Formal.SHIGURE.Part4.Ariadne.AffineSplitSegments

/-! # Composition after affine subdivision in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory Subdivision
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
  (e : Edge V) (f g : A ≃ᵃ[k] A) (comp : g * f = R e)

local notation "splitEdge" => factor L R e f g comp

variable (K : Cells.{w,t,r,s} V) (c : K.F → A)
  (align : ∀ d, (AffineTower.word R (K.left d)).linear = (AffineTower.word R (K.right d)).linear)
  (D : Layout K) (h : e ∈ D.always) (S : Set D.Candidate)

local notation "originalFrame" => frame L R K c align
local notation "expandPair" => Factor.pairBackward (factor L R e f g comp) D h S (frame L R K c align)

/-- The actual expanded edge operations compose back to the
repaired affine map, for every input and every middle parameter. -/
theorem composite_value (a : Repair originalFrame D S) (b : (splitEdge).Mid) (x : A) :
    let y := (expandPair).obj (a,⟨b⟩)
    (show A ≃ᵃ[k] A from y.op (second e)) ((show A ≃ᵃ[k] A from y.op (first e)) x) =
      (show A ≃ᵃ[k] A from a.op e) x := by
  dsimp only
  rw [first_value, second_value]
  have eq : g (midLabel L R e f g comp b + f x) =
      g.linear (midLabel L R e f g comp b) + g (f x) := g.map_vadd _ _
  have v : g (f x) = R e x := congrArg (fun d : A ≃ᵃ[k] A => d x) comp
  rw [eq, ← add_assoc, sub_add_cancel, v, ← a.adjusted_coord, Selection.adjusted, base, action]
  rfl

end SHIGURE.Ariadne.AffineTower
