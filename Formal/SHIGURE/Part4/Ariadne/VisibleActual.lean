import Formal.SHIGURE.Part4.Ariadne.VisibleCompression
import Formal.SHIGURE.Part4.Ariadne.VisibleData

/-! # A finite presentation of the actual public relations in Theorem 11.7 -/

noncomputable section
namespace SHIGURE.Ariadne.Visible
open Assembly Blocks Fiber
open CategoryTheory Quiver Piece
universe l o u v w t i j m n s r
variable {V : Type u} [Quiver.{v} V] {E : Type w} [Category.{t} E]
  {B : Type i} [Category.{j} B] {D : Type m} [Category.{n} D]
  {p : E ⥤ B} {q : B ⥤ D} {X : V → E}
  {K : Cells.{u,v,s,r} V} {R : Selection p q X}
  {k : Type o} [Field k] [∀ x, Module k (R.A x)]
  {L : Layout K} {H : Frame K R} {J : Type l}
open Module
variable [∀ x, FiniteDimensional k (R.A x)] (fin : K.IsFinite) (C : Chart k L H)

include fin in
/-- The row bound uses just the public part of the actual edge space.
It also applies to any intermediate region generated as a chart. -/
theorem chart_presentation :
    let Z := Partition.Public k L C.O C.U R
    let S := actual k C.lin L C.O C.U H C.fixed
    (∃ (n : ℕ) (a : Fin n → Dual k Z) (b : Fin n → k),
      n ≤ finrank k Z ∧ LinearIndependent k a ∧
        ∀ z : Z, z ∈ relation S ↔ ∀ i, a i z = b i) ∨
    (∀ z : Z, z ∈ relation S ↔ (0 : k) = 1) := by
  letI := Partition.public_finite k L C.O C.U R fin
  exact presentation (actual k C.lin L C.O C.U H C.fixed)

end SHIGURE.Ariadne.Visible
