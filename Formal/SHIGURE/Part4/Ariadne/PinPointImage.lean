import Formal.SHIGURE.Part4.Ariadne.PinPointRepair
import Formal.SHIGURE.Part4.Ariadne.PinPointForcing

/-! # The singleton shared relation of Proposition 11.10 -/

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

/-- Read the original coordinates on every repair of the point
environment with the prescribed permissions. -/
def output (q : Repair (pin D L R c align p) (layout D) (scope D S)) : Edge V → A :=
  read D L R c (value D L R c align p) align q

/-- Proposition 11.10. The new faces force the prescribed values
outside the fixed part. Every fixed edge already has value zero. -/
theorem output_eq (q : Repair (pin D L R c align p) (layout D) (scope D S)) :
    output D L R c align p q = value D L R c align p := by
  funext e
  by_cases h : e ∈ D.P.edges
  · change label _ _ _ (q.coord (old D e)) = _
    rw [repair_coord, q.fixed _ ((edge_part D D.P e).mpr h), base, sub_self,
      value_fixed _ _ _ _ _ _ _ h]
  · exact force D L R c (value D L R c align p) align q ⟨e, h⟩

/-- Every permitted shared point is isolated by an actual affine
environment, with no assumption about the size of the field. -/
theorem singleton :
    Set.range (output D L R c align p) = {value D L R c align p} := by
  ext v
  constructor
  · rintro ⟨q, rfl⟩
    exact output_eq D L R c align p q
  · rintro (rfl : v = _)
    exact ⟨extend D L R c align p, output_eq D L R c align p _⟩

end SHIGURE.Ariadne.Pin
