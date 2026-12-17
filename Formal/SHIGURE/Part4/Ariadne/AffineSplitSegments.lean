import Formal.SHIGURE.Part4.Ariadne.AffineSplitLabels
import Formal.SHIGURE.Part4.Ariadne.SubdivisionPairLabels
import Formal.SHIGURE.Part4.Ariadne.AffineLawRepair

/-! # Recovering the two affine operations in Theorem 11.13 -/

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

/-- The first operation of every expansion evaluates the first
factor and then adds the chosen middle label. -/
theorem first_value (a : Repair originalFrame D S) (b : (splitEdge).Mid) (x : A) :
    let y := (expandPair).obj (a,⟨b⟩)
    (show A ≃ᵃ[k] A from y.op (first e)) x = midLabel L R e f g comp b + f x := by
  intro y
  have hy : y.coord (first e) = b := ((splitEdge).pairBackward_segments D h S originalFrame a b).1
  rw [← y.adjusted_coord, Selection.adjusted, Factor.base_first, hy, mid_action]
  rfl

/-- On the second segment the prescribed old correction is reduced
by the transport through the second linear part. -/
theorem second_value (a : Repair originalFrame D S) (b : (splitEdge).Mid) (x : A) :
    let y := (expandPair).obj (a,⟨b⟩)
    (show A ≃ᵃ[k] A from y.op (second e)) x =
      label L R e.2.1 (a.coord e) - g.linear (midLabel L R e f g comp b) + g x := by
  intro y
  have hy : y.coord (second e) = a.coord e - (splitEdge).rhoRight b :=
    ((splitEdge).pairBackward_segments D h S originalFrame a b).2
  rw [← y.adjusted_coord, Selection.adjusted, Factor.base_second, hy]
  change (show A ≃ᵃ[k] A from (splitEdge).right ≫
    (selection L R).act (a.coord e - (splitEdge).rhoRight b)) x = _
  rw [action, map_sub, right_label]
  rfl

end SHIGURE.Ariadne.AffineTower
