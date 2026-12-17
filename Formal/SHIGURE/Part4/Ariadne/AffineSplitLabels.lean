import Formal.SHIGURE.Part4.Ariadne.AffineSplitData
import Formal.SHIGURE.Part4.Ariadne.SubdivisionCoordData

/-! # The two transports at an affine subdivision in Theorem 11.13 -/

noncomputable section
namespace SHIGURE.Ariadne.AffineTower
open CategoryTheory Subdivision
universe u v w t r s
variable {k : Type u} [Field k] {A : Type v} [AddCommGroup A] [Module k A]

variable {V : Type w} [Quiver.{t} V] (L R : Edge V → (A ≃ᵃ[k] A))
  (e : Edge V) (f g : A ≃ᵃ[k] A) (comp : g * f = R e)

local notation "splitEdge" => factor L R e f g comp

/-- Read the translation introduced by the first segment using
the actual vertical subgroup at the inserted point. -/
def midLabel : (splitEdge).Mid ≃+ A := label L R e.1

/-- The actual automorphism at the inserted vertex is a translation. -/
theorem mid_action (a : (splitEdge).Mid) :
    (splitEdge).selection.act a = shift k (midLabel L R e f g comp a) :=
  action L R (x := e.1) a

/-- Read the translation from a commuting square, with no
assumption on whether its affine edge fixes zero. -/
theorem commute_label (d : A ≃ᵃ[k] A) (a b : A)
    (h : shift k b * d = d * shift k a) : b = d.linear a := by
  have v := mul_right_cancel (h.trans (move d a))
  exact (add_zero _).symm.trans ((congrArg (fun g : A ≃ᵃ[k] A => g 0) v).trans (add_zero _))

/-- The first transport is computed on the original vector space. -/
theorem left_label (a : (selection L R).A e.1) :
    midLabel L R e f g comp ((splitEdge).rhoLeft a) = f.linear (label L R e.1 a) := by
  have eq := (splitEdge).selection.edge_spec (first e) a
  rw [Factor.base_first] at eq
  change (show point k A ⟶ point k A from f) ≫
    (splitEdge).selection.act ((splitEdge).rhoLeft a) = (selection L R).act a ≫ _ at eq
  rw [mid_action, action] at eq
  exact commute_label f _ _ eq

/-- The second transport uses the second linear part. -/
theorem right_label (a : (splitEdge).Mid) :
    label L R e.2.1 ((splitEdge).rhoRight a) = g.linear (midLabel L R e f g comp a) := by
  have eq := (splitEdge).selection.edge_spec (second e) a
  rw [Factor.base_second] at eq
  change (show point k A ⟶ point k A from g) ≫
    (selection L R).act ((splitEdge).rhoRight a) = (splitEdge).selection.act a ≫ _ at eq
  rw [mid_action, action] at eq
  exact commute_label g _ _ eq

end SHIGURE.Ariadne.AffineTower
